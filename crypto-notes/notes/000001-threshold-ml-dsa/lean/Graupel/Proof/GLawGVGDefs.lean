import Graupel.Statement.RejectionAbstract
import Graupel.Statement.RejectionSimulator
open Graupel.Rejection Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset

namespace Mldsa.LawG.VG
open Graupel.Rejection.Abstract (Layout)

structure _root_.Graupel.Rejection.TestPlan.OK (P : TestPlan) : Prop where
  t_pos : 0 < P.modulus
  range : ∀ l < P.modulus, ∀ lam, P.accepts l lam = true → (P.low : ℤ) ≤ P.arg l lam ∧ P.arg l lam ≤ P.high
  gap : ∀ l < P.modulus, ∀ lam lam', P.accepts l lam = true → P.accepts l lam' = true → lam ≠ lam' →
    (P.gap : ℤ) ≤ |P.arg l lam - P.arg l lam'|
  lo_pos : P.floor + P.gap ≤ P.low
  hi_lt : P.high < P.modulus
  ne : ∀ l < P.modulus, ∃ lam, P.accepts l lam = true
  sg_pos : 0 < P.gap

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V : Type} {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}

noncomputable def rejSum (P : TestPlan) (q : ℤ → ℝ) (w : Fin (2 ^ P.maskBits) → ℝ) (l : ℕ) (s : ℤ) : ℝ :=
  ∑ lam, if P.accepts l lam = true then 0 else w lam * q (P.arg l lam - s)

noncomputable def refSum (P : TestPlan) (u : ℝ) (l : ℕ) (s k : ℤ) : ℝ :=
  ∑ lam, if P.accepts l lam = true ∧ k ≤ P.arg l lam - s then
    1 / 2 ^ P.maskBits * Real.exp (-(u * (P.arg l lam - s))) else 0

noncomputable def keptSum (P : TestPlan) (q : ℤ → ℝ) (w : Fin (2 ^ P.maskBits) → ℝ) (l : ℕ) (s k : ℤ) : ℝ :=
  ∑ lam, if P.accepts l lam = true ∧ k ≤ P.arg l lam - s then w lam * q (P.arg l lam - s) else 0

structure Use (Y : Layout ι J) (V Ξ : Type) (P : TestPlan) where
  v : J → V → ι → ℝ
  supp : ∀ j a i, i ∉ Y.I j → v j a i = 0
  Sint : J → V → (ι → ℝ) → ℤ
  r : J → V → ℝ
  Pm : J → V → Ξ → Fin (2 ^ P.maskBits) → ℝ
  P0 : Fin P.modulus → ℝ

noncomputable def Use.acts (P : TestPlan) (q : ℤ → ℝ) (U : Use Y V Ξ P) (S : Source Ξ ι) :
    Tests Y V (Fin P.modulus) Ξ where
  v := U.v
  supp := U.supp
  P0 := fun _ _ l => U.P0 l
  g := fun j a l => Real.exp (-U.r j a) * TestPlan.acceptedMass P q l / U.P0 l
  pa := fun j a l ξ => TestPlan.acceptedSum P q (U.Pm j a ξ) l (U.Sint j a (S.x ξ))
  pr := fun j a l ξ => rejSum P q (U.Pm j a ξ) l (U.Sint j a (S.x ξ))

end Mldsa.LawG.VG
