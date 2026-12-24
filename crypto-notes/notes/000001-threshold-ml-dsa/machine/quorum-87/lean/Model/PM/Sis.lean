import Model.Problems
/-! Module-SIS for [A | t | I]. -/
namespace E2E
open Lean.Grind MM Fields Classical Skel
open Sig.Assemble (ofInts matVec)

structure Sis where
  (z c e : Nat → Int)
/-- A z − c t + e = 0, (z, c) is not 0, and the coefficients of z, c, e are at most β.1, β.2.1, β.2.2 in size. -/
def Sis.Ok (β : Nat × Nat × Nat) (A : Mat) (t : List Fq) (x : Sis) : Prop :=
  (∀ n, n < 1792 → (x.z n).natAbs ≤ β.1) ∧ (∀ n, n < 256 → (x.c n).natAbs ≤ β.2.1) ∧ (∀ n, n < 2048 → (x.e n).natAbs ≤ β.2.2) ∧
  ((∃ n, n < 1792 ∧ x.z n ≠ 0) ∨ ∃ n, n < 256 ∧ x.c n ≠ 0) ∧
  ∀ i, i < 8 → matVec A (polysQ x.z) i - ofInts x.c * polyQ (t.getD · 0) 0 i + polysQ x.e i = 0
/-- For a uniform (A, t). With β.2.1 = 0 it is the problem for [A | I]. -/
noncomputable def succSIS (β : Nat × Nat × Nat) (B : Mat → List Fq → Dist Sis) : Rat :=
  matLaw.E fun A => flatT.E fun t => (B A t).Pr fun x => decide (x.Ok β A t)
/-- The bounds for two signatures of one request, and for two signatures with one c̃. -/
def sisWide : Nat × Nat × Nat := (1048336, 2, 2063363)
def sisStd : Nat × Nat × Nat := (1048334, 0, 1047552)

end E2E
