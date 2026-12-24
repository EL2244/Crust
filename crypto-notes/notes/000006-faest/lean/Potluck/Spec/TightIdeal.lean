import Potluck.Spec.TightStatement
import Faest.Spec.QIdealCipher
/-!
# The quantum figures at the proved value for the tree

`Tight.Numbers`, `Tight.ThresholdNumbers`, `Tight.SignNumbers` and `QSignNumbers` take a value for the tree that is below the
bounds of `QIdealTree` and `QIdealTreeZero`. Their figures also hold at these bounds, with `2^27` ordinary signatures in
the place of `2^28` in `SignNumbers` at `λ = 128`. The bounds are averages over an ideal cipher, while the hypotheses here are about AES,
so they remain hypotheses. The key terms keep their heuristic values.
-/
namespace Faest
open Quantum.Sign
namespace Tight

/-- `Generic`, with the value of `QIdealTreeZero` for the tree. -/
def GenericIdeal (C : Ctx) (strong : Bool) (A : C.QPreForger) (q qp : Nat) : Prop :=
  Quantum.keyTerms C strong A qp ≤ generic C (2 ^ 64) ((if C.P.lam = 128 then 16 else 30) * q) ∧
    TreeHides C strong A qp 64 (C.qidealTreeZero q (2 ^ 86))

def NumbersIdeal : Prop := ForAllQPre fun C strong A q qp => C.ModuliIrreducible → (∀ pk, (A.run pk).Unitary) →
  (C.P.lam, q) ∈ [(128, 2 ^ 50), (192, 2 ^ 81), (256, 2 ^ 112)] → GenericIdeal C strong A q qp →
  probQROM (C.qPreGame strong A) ≤ 1 / 2

open Static in
def ThresholdNumbersIdeal : Prop := ForAllQuantumSetups fun G E A q => ∀ F strong (h n : Nat),
  G.C.TablesOK → G.C.WtreeInjective → G.C.ModuliIrreducible → (∀ pk shares, (A.run pk shares).Unitary) →
  q = { hash := fun _ => h, sign := 0, check := n, presign := n, round1 := n, round2 := n } →
  (G.C.P.lam, h, n) ∈ [(128, 2 ^ 50, 2 ^ 50), (192, 2 ^ 81, 2 ^ 64), (256, 2 ^ 112, 2 ^ 64)] →
  qAdvPrf probQROM F (quantumExperiment E strong A) ≤ 1 / 32 → GenericIdeal G.C strong (quantumReduction E A) h n →
  probQROM (quantumGame E F strong A) ≤ 1 / 2

end Tight

/-- `GenericTree`, with the value of `QIdealTree` for the tree. -/
def Quantum.Sign.GenericTreeIdeal (C : Ctx) (strong : Bool) (B : C.QPreForger) (n : Nat) (watching : Bool) (N q : Nat) : Prop :=
  Generic C strong B n watching N q ∧ C.advQTree (1 / 2 ^ 10) (Quantum.treeAdv C strong B n) ≤
    C.qidealTree ((if watching then if C.P.lam = 128 then 3 else 5 else 1) * q) (2 ^ 22 * N)

def Tight.SignNumbersIdeal : Prop := ForAllQSign fun C strong A q qs qp => C.ModuliIrreducible → (∀ pk, (A.run pk).Unitary) →
  ∀ N m, qp + qs ≤ N → qs ≤ 2 ^ m → (C.P.lam, m) ∈ [(128, 27), (192, 56), (256, 64)] →
  let α := C.qidealTreeZero (q + 2 ^ 22 * 2 ^ m) (2 ^ 22 * N)
  (let R := remembered C (randomised C A)
   (C.P.lam, N, q) ∈ [(128, 2 ^ 64, 2 ^ 50), (192, 2 ^ 64, 2 ^ 81), (256, 2 ^ 64, 2 ^ 112)] → Repeats C A 1 →
    GenericTreeIdeal C strong (withoutSign C qp R) (qp + qs) false N q → Tight.TreeHidesSigning C strong R qp 64 α →
    probQROM (C.qPreGame strong (randomised C A)) ≤ 1 / 2) ∧
  (let R := remembered C A
   (C.P.lam, N, q) ∈ [(128, 2 ^ 32, 2 ^ 33), (128, 2 ^ 64, 2 ^ 25), (192, 2 ^ 64, 2 ^ 53), (256, 2 ^ 64, 2 ^ 74)] →
    GenericTreeIdeal C strong (withoutSign C qp (watched C R)) (qp + qs) true N q →
    Tight.TreeHidesSigning C strong R qp 64 α → probQROM (C.qPreGame strong A) ≤ 1 / 2)

def QSignNumbersIdeal : Prop := ForAllQSign fun C strong A q qs qp => qp = 0 → ∀ N, qs ≤ N →
  ((C.P.lam, N, q) ∈ [(128, 2 ^ 64, 2 ^ 50), (192, 2 ^ 64, 2 ^ 81), (256, 2 ^ 64, 2 ^ 113)] → Repeats C A 1 →
    GenericTreeIdeal C strong (withoutSign C 0 (remembered C (randomised C A))) qs false N q →
    probQROM (C.qPreGame strong (randomised C A)) ≤ 1 / 2) ∧
  ((C.P.lam, N, q) ∈ [(128, 2 ^ 32, 2 ^ 33), (128, 2 ^ 64, 2 ^ 26), (192, 2 ^ 64, 2 ^ 54), (256, 2 ^ 64, 2 ^ 75)] →
    GenericTreeIdeal C strong (withoutSign C 0 (watched C (remembered C A))) qs true N q → probQROM (C.qPreGame strong A) ≤ 1 / 2)

/-- `Generic` and `GenericTree` imply their forms in this file, and the numbers of calls are in the range of `QIdealTreeZero`. -/
def Tight.IdealWeaker : Prop := ForSets fun _ C =>
  (∀ strong A q qp, Tight.Generic C strong A q qp → Tight.GenericIdeal C strong A q qp) ∧
  (∀ strong B n w N q, GenericTree C strong B n w N q → GenericTreeIdeal C strong B n w N q) ∧
  ∀ q m : Nat, (C.P.lam, q, m) ∈ [(128, 2 ^ 50, 28), (192, 2 ^ 81, 56), (256, 2 ^ 112, 64)] →
    q + 2 ^ 22 * 2 ^ m ≤ 2 ^ (if C.P.lam = 128 then 51 else if C.P.lam = 192 then 82 else 113) ∧
    generic C (2 ^ 64) q + 1 / 2 ^ 45 < C.qidealTreeZero q (2 ^ 86)

end Faest
