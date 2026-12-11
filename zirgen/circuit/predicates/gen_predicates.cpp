// Copyright 2025 RISC Zero, Inc.
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

#include "zirgen/circuit/predicates/predicates.h"
#include "zirgen/circuit/recursion/code.h"
#include "zirgen/circuit/verify/merkle.h"
#include "zirgen/circuit/verify/wrap_recursion.h"
#include "zirgen/circuit/verify/wrap_rv32im.h"
#include "zirgen/circuit/verify/wrap_zirgen.h"
#include "zirgen/compiler/codegen/codegen.h"

using namespace zirgen;
using namespace zirgen::verify;
using namespace zirgen::predicates;
using Zll::DigestKind;
namespace cl = llvm::cl;

static cl::opt<std::string> predicate("predicate", cl::desc("Emit a single named predicate"));
static bool selected(const std::string& name) {
  return predicate.empty() || name == predicate.getValue();
}

VerifyInfo
verifyAndValidate(DigestVal root, ReadIopVal seal, size_t po2, const CircuitInterface& circuit) {
  auto info = zirgen::verify::verify(seal, po2, circuit);
  Val codeRootIndex = seal.readBaseVals(1)[0];
  auto merklePath = seal.readDigests(recursion::kAllowedCodeMerkleDepth);
  verifyMerkleGroupMember(info.codeRoot, codeRootIndex, merklePath, root);
  return info;
}

template <typename T>
static T getRecursiveObj(DigestVal root, ReadIopVal seal, const CircuitInterface& circuit) {
  auto info = verifyAndValidate(root, seal, recursion::kRecursionPo2, circuit);
  DigestVal innerRoot = intoDigest(llvm::ArrayRef<Val>(info.out).slice(0, 16), DigestKind::Default);
  DigestVal innerOut = intoDigest(llvm::ArrayRef<Val>(info.out).slice(16, 16), DigestKind::Sha256);
  auto dataVec = seal.readBaseVals(T::size);
  llvm::ArrayRef<Val> stream(dataVec);
  T data(stream);
  assert_eq(data.digest(), innerOut);
  assert_eq(innerRoot, root);
  return data;
}

// Verify the recursion VM seal encoded in the IOP and return the assumption that it verifies.
// The caller must check the root on the returned assumption and decide if it is acceptable.
static Assumption
verifyAssumption(DigestVal condRoot, ReadIopVal seal, const CircuitInterface& circuit) {
  // Does the same work as verify and validate, without having a root to check against.
  auto info = zirgen::verify::verify(seal, recursion::kRecursionPo2, circuit);
  Val codeRootIndex = seal.readBaseVals(1)[0];
  auto merklePath = seal.readDigests(recursion::kAllowedCodeMerkleDepth);
  auto calculatedRoot = calculateMerkleProofRoot(info.codeRoot, codeRootIndex, merklePath);

  // Decode the two globals and ensure the first is equal to the calculated root.
  DigestVal innerRoot = intoDigest(llvm::ArrayRef<Val>(info.out).slice(0, 16), DigestKind::Default);
  DigestVal innerOut = intoDigest(llvm::ArrayRef<Val>(info.out).slice(16, 16), DigestKind::Sha256);
  assert_eq(innerRoot, calculatedRoot);

  // Read an additional boolean Val to indicate whether the assumption control
  // root is zero. If it is zero, this means "default" and the root that was
  // calculatedRoot needs to match the control root on the conditional receipt.
  // Otherwise, we return the control root as is and the resolve check will
  // ensure consistency with the conditional claim.
  Val zeroAssumeRoot = seal.readBaseVals(1)[0];
  eqz(zeroAssumeRoot * (1 - zeroAssumeRoot));
  std::vector zeroVec(16, Val(0));
  auto zeroHash = intoDigest(zeroVec, DigestKind::Default);
  assert_eq(select(zeroAssumeRoot, {condRoot, calculatedRoot}), condRoot);
  DigestVal assumRoot = select(zeroAssumeRoot, {calculatedRoot, zeroHash});

  Assumption assum;
  assum.claim = innerOut;
  assum.controlRoot = assumRoot;
  return assum;
}

template <typename T> static void writeOutObj(Buffer out, T outData) {
  std::vector<Val> outStream;
  outData.write(outStream);
  doExtern("write", "", 0, outStream);
  out.setDigest(1, outData.digest(), "outDigest");
}

void addRv32imV2Lift(Module& module, const std::string name, const std::string& irPath) {
  auto circuit = getInterfaceZirgen(module.getModule().getContext(), irPath);
  for (size_t po2 = 14; po2 < 25; ++po2) {
    if (!selected(name + "_" + std::to_string(po2)))
      continue;
    module.addFunc<3>(name + "_" + std::to_string(po2),
                      {gbuf(recursion::kOutSize), ioparg(), ioparg()},
                      [&](Buffer out, ReadIopVal rootIop, ReadIopVal seal) {
                        DigestVal root = rootIop.readDigests(1)[0];
                        VerifyInfo info = zirgen::verify::verify(seal, po2, *circuit);
                        llvm::ArrayRef inStream(info.out);
                        ReceiptClaim claim = ReceiptClaim::fromRv32imV2(inStream, po2);
                        writeOutObj(out, claim);
                        out.setDigest(0, root, "root");
                      });
  }
}

void addRv32imV2LiftPovw(Module& module, const std::string name, const std::string& irPath) {
  auto circuit = getInterfaceZirgen(module.getModule().getContext(), irPath);
  for (size_t po2 = 14; po2 < 25; ++po2) {
    if (!selected(name + "_" + std::to_string(po2)))
      continue;
    module.addFunc<3>(name + "_" + std::to_string(po2),
                      {gbuf(recursion::kOutSize), ioparg(), ioparg()},
                      [&](Buffer out, ReadIopVal rootIop, ReadIopVal seal) {
                        DigestVal root = rootIop.readDigests(1)[0];
                        VerifyInfo info = zirgen::verify::verify(seal, po2, *circuit);
                        llvm::ArrayRef inStream(info.out);
                        auto claimAndNonce = readReceiptClaimAndPovwNonce(inStream, po2);
                        auto workClaim = wrap_povw(po2, claimAndNonce.second, claimAndNonce.first);
                        writeOutObj(out, workClaim);
                        out.setDigest(0, root, "root");
                      });
  }
}

// The words of KECCAK_CONTROL_ROOT in risc0/circuit/keccak/src/control_id.rs.
static const uint32_t kKeccakControlRoot[8] = {0x280f4520,
                                               0x6cf6f420,
                                               0x270aa6a6,
                                               0x08cd8be3,
                                               0x1e3873a3,
                                               0x46d280c1,
                                               0x48c19c43,
                                               0x10ee2efe};

// Verify a Keccak lift seal of the given height and return the assumption it proves.
static Assumption
verifyKeccakAssumption(ReadIopVal& seal, size_t keccakPo2, const CircuitInterface& keccak) {
  VerifyInfo keccakInfo = zirgen::verify::verify(seal, keccakPo2, keccak);
  llvm::ArrayRef keccakStream(keccakInfo.out);
  Assumption assum;
  assum.claim = readSha(keccakStream);
  Val totalCycles = readVal(keccakStream);
  eq(totalCycles, size_t(1) << keccakPo2);
  std::vector<Val> keccakRoot;
  for (uint32_t word : kKeccakControlRoot) {
    keccakRoot.push_back(word);
  }
  assum.controlRoot = intoDigest(keccakRoot, DigestKind::Poseidon2);
  return assum;
}

void addRv32imV2KeccakLift(Module& module,
                           const std::string& irPath,
                           const std::string& keccakIrPath,
                           size_t po2,
                           size_t keccakPo2) {
  std::string name =
      "lift_rv32im_v2_" + std::to_string(po2) + "_keccak_" + std::to_string(keccakPo2);
  if (!selected(name))
    return;
  auto circuit = getInterfaceZirgen(module.getModule().getContext(), irPath);
  auto keccak = getInterfaceZirgen(module.getModule().getContext(), keccakIrPath);
  module.addFunc<6>(name,
                    {gbuf(recursion::kOutSize), ioparg(), ioparg(), ioparg(), ioparg(), ioparg()},
                    [&](Buffer out,
                        ReadIopVal rootIop,
                        ReadIopVal seal,
                        ReadIopVal keccakSeal,
                        ReadIopVal tailIop,
                        ReadIopVal journalIop) {
                      DigestVal root = rootIop.readDigests(1)[0];
                      VerifyInfo info = zirgen::verify::verify(seal, po2, *circuit);
                      llvm::ArrayRef inStream(info.out);
                      ReceiptClaim cond = ReceiptClaim::fromRv32imV2(inStream, po2);
                      Assumption assum = verifyKeccakAssumption(keccakSeal, keccakPo2, *keccak);

                      DigestVal tail = intoDigest(tailIop.readBaseVals(16), DigestKind::Sha256);
                      DigestVal journal =
                          intoDigest(journalIop.readBaseVals(16), DigestKind::Sha256);
                      writeOutObj(out, resolve(cond, assum, tail, journal));
                      out.setDigest(0, root, "root");
                    });
}

template <typename Claim, typename Func>
void addJoin(Module& module, const std::string& name, Func func) {
  if (!selected(name))
    return;
  module.addFunc<4>(name,
                    {gbuf(recursion::kOutSize), ioparg(), ioparg(), ioparg()},
                    [&](Buffer out, ReadIopVal rootIop, ReadIopVal in1, ReadIopVal in2) {
                      auto circuit = getInterfaceRecursion();
                      DigestVal root = rootIop.readDigests(1)[0];
                      Claim val1 = getRecursiveObj<Claim>(root, in1, *circuit);
                      Claim val2 = getRecursiveObj<Claim>(root, in2, *circuit);
                      auto outData = func(val1, val2);
                      writeOutObj(out, outData);
                      out.setDigest(0, root, "root");
                    });
}

template <typename Claim, typename Func>
void addResolve(Module& module, const std::string& name, Func func) {
  if (!selected(name))
    return;
  module.addFunc<6>(name,
                    {gbuf(recursion::kOutSize), ioparg(), ioparg(), ioparg(), ioparg(), ioparg()},
                    [&](Buffer out,
                        ReadIopVal rootIop,
                        ReadIopVal condIop,
                        ReadIopVal assumIop,
                        ReadIopVal tailIop,
                        ReadIopVal journalIop) {
                      auto circuit = getInterfaceRecursion();
                      DigestVal root = rootIop.readDigests(1)[0];
                      Claim cond = getRecursiveObj<Claim>(root, condIop, *circuit);
                      Assumption assum = verifyAssumption(root, assumIop, *circuit);

                      // NOTE: readBaseVals is used here instead of readDigest
                      // because we need to read in the SHA-256 digest as
                      // halves and then call intoDigest. Poseidon2 digests can
                      // be read in directly since they are encoded as words.
                      DigestVal tail = intoDigest(tailIop.readBaseVals(16), DigestKind::Sha256);
                      DigestVal journal =
                          intoDigest(journalIop.readBaseVals(16), DigestKind::Sha256);
                      auto outData = func(cond, assum, tail, journal);
                      writeOutObj(out, outData);
                      out.setDigest(0, root, "root");
                    });
}

void addResolveKeccak(Module& module, const std::string& keccakIrPath, size_t keccakPo2) {
  std::string name = "resolve_keccak_" + std::to_string(keccakPo2);
  if (!selected(name))
    return;
  auto keccak = getInterfaceZirgen(module.getModule().getContext(), keccakIrPath);
  module.addFunc<6>(name,
                    {gbuf(recursion::kOutSize), ioparg(), ioparg(), ioparg(), ioparg(), ioparg()},
                    [&](Buffer out,
                        ReadIopVal rootIop,
                        ReadIopVal condIop,
                        ReadIopVal keccakSeal,
                        ReadIopVal tailIop,
                        ReadIopVal journalIop) {
                      auto circuit = getInterfaceRecursion();
                      DigestVal root = rootIop.readDigests(1)[0];
                      ReceiptClaim cond = getRecursiveObj<ReceiptClaim>(root, condIop, *circuit);
                      Assumption assum = verifyKeccakAssumption(keccakSeal, keccakPo2, *keccak);

                      DigestVal tail = intoDigest(tailIop.readBaseVals(16), DigestKind::Sha256);
                      DigestVal journal =
                          intoDigest(journalIop.readBaseVals(16), DigestKind::Sha256);
                      writeOutObj(out, resolve(cond, assum, tail, journal));
                      out.setDigest(0, root, "root");
                    });
}

template <typename Claim, typename Func>
void addUnary(Module& module, const std::string& name, Func func) {
  if (!selected(name))
    return;
  module.addFunc<3>(name,
                    {gbuf(recursion::kOutSize), ioparg(), ioparg()},
                    [&](Buffer out, ReadIopVal rootIop, ReadIopVal in) {
                      auto circuit = getInterfaceRecursion();
                      DigestVal root = rootIop.readDigests(1)[0];
                      Claim val = getRecursiveObj<Claim>(root, in, *circuit);
                      auto outData = func(val);
                      writeOutObj(out, outData);
                      out.setDigest(0, root, "root");
                    });
}

template <typename Func> void addUnion(Module& module, const std::string& name, Func func) {
  if (!selected(name))
    return;
  module.addFunc<4>(name,
                    {gbuf(recursion::kOutSize), ioparg(), ioparg(), ioparg()},
                    [&](Buffer out, ReadIopVal rootIop, ReadIopVal leftIop, ReadIopVal rightIop) {
                      auto circuit = getInterfaceRecursion();
                      DigestVal root = rootIop.readDigests(1)[0];
                      Assumption left = verifyAssumption(root, leftIop, *circuit);
                      Assumption right = verifyAssumption(root, rightIop, *circuit);

                      auto outData = func(left, right);
                      writeOutObj(out, outData);
                      out.setDigest(0, root, "root");
                    });
}

static cl::opt<std::string>
    outputDir("output-dir", cl::desc("Output directory"), cl::value_desc("dir"), cl::Required);

static cl::opt<std::string>
    rv32imV2IR("rv32im-v2-ir",
               cl::desc("rv32im-v2 validity polynomial IR"),
               cl::value_desc("path"),
               cl::init("bazel-bin/zirgen/circuit/rv32im/v2/dsl/validity.ir"));

static cl::opt<std::string> keccakIR("keccak-ir",
                                     cl::desc("Keccak validity polynomial IR"),
                                     cl::value_desc("path"),
                                     cl::init("bazel-bin/zirgen/circuit/keccak/validity.ir"));

int main(int argc, char* argv[]) {
  llvm::InitLLVM y(argc, argv);
  registerEdslCLOptions();
  llvm::cl::ParseCommandLineOptions(argc, argv, "gen_predicates edsl");

  Module module;
  if (selected("test_recursion_circuit")) {
    module.addFunc<2>("test_recursion_circuit",
                      {gbuf(recursion::kOutSize), ioparg()},
                      [&](Buffer out, ReadIopVal iop) {
                        auto hashes = iop.readDigests(2);

                        auto folded = fold(hashes[0], hashes[1]);
                        auto claim = taggedStruct("risc0.TestRecursionCircuit", {folded}, {});

                        // Test folding together the two input digests.
                        out.setDigest(0, hashes[0], "root");
                        out.setDigest(1, claim, "claim");
                      });
  }

  addRv32imV2Lift(module, "lift_rv32im_v2", rv32imV2IR.getValue());
  addRv32imV2LiftPovw(module, "lift_rv32im_v2_povw", rv32imV2IR.getValue());
  for (size_t po2 = 20; po2 < 22; ++po2) {
    for (size_t keccakPo2 = 14; keccakPo2 < 19; ++keccakPo2) {
      addRv32imV2KeccakLift(module, rv32imV2IR.getValue(), keccakIR.getValue(), po2, keccakPo2);
    }
  }

  addJoin<ReceiptClaim>(module, "join", [&](ReceiptClaim a, ReceiptClaim b) { return join(a, b); });
  addJoin<WorkClaim<ReceiptClaim>>(
      module, "join_povw", [&](WorkClaim<ReceiptClaim> a, WorkClaim<ReceiptClaim> b) {
        return join_povw(a, b);
      });
  addJoin<WorkClaim<ReceiptClaim>>(
      module, "join_unwrap_povw", [&](WorkClaim<ReceiptClaim> a, WorkClaim<ReceiptClaim> b) {
        return unwrap_povw(join_povw(a, b));
      });

  addResolve<ReceiptClaim>(
      module, "resolve", [&](ReceiptClaim a, Assumption b, DigestVal tail, DigestVal journal) {
        return resolve(a, b, tail, journal);
      });
  addResolve<WorkClaim<ReceiptClaim>>(
      module,
      "resolve_povw",
      [&](WorkClaim<ReceiptClaim> a, Assumption b, DigestVal tail, DigestVal journal) {
        return resolve_povw(a, b, tail, journal);
      });
  addResolve<WorkClaim<ReceiptClaim>>(
      module,
      "resolve_unwrap_povw",
      [&](WorkClaim<ReceiptClaim> a, Assumption b, DigestVal tail, DigestVal journal) {
        return unwrap_povw(resolve_povw(a, b, tail, journal));
      });

  for (size_t keccakPo2 = 14; keccakPo2 < 19; ++keccakPo2) {
    addResolveKeccak(module, keccakIR.getValue(), keccakPo2);
  }

  addUnary<ReceiptClaim>(module, "identity", [&](ReceiptClaim a) { return identity(a); });

  addUnary<WorkClaim<ReceiptClaim>>(
      module, "unwrap_povw", [&](WorkClaim<ReceiptClaim> a) { return unwrap_povw(a); });

  addUnion(
      module, "union", [&](Assumption left, Assumption right) { return unionFunc(left, right); });

  mlir::PassManager pm(module.getModule()->getContext());
  if (failed(applyPassManagerCLOptions(pm))) {
    exit(1);
  }
  module.addOptimizationPasses(pm);
  pm.nest<mlir::func::FuncOp>().addPass(createEmitRecursionPass(outputDir));

  if (failed(pm.run(module.getModule()))) {
    llvm::errs() << "Unable to run recursion pipeline\n";
    exit(1);
  }
}
