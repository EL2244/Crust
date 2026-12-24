import Graupel.Proof.Rejection.ChaosSpec
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Nat

namespace Mldsa.LawG.Num

def nu2 (p m : ℕ) : ℚ :=
  if m = 2 then (if p = 6 then 165 else if p = 12 then 3306 else 146281)
  else 2 * ((2 * m)! : ℚ) * (27183 / 10000 * (p + 1) / (2 * m)) ^ (2 * m)

def theta (m : ℕ) : ℚ := 64 * 2 ^ (m - 2)

def k1 (p : ℕ) : ℚ := if p = 6 then 12 else if p = 12 then 97 / 2 else 305

def k2 (p m : ℕ) : ℚ :=
  if m = 0 then 1 else if m = 1 then k1 p else ((p - 1) * 2 ^ (m - 1) + theta m) * nu2 p m

def NuOK (p : ℕ) : Prop := ∀ m, 2 ≤ m → nrm gaussian₁ p (h' (2 * m)) ^ 2 ≤ (nu2 p m : ℝ)

def Even3 (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ p ∈ ({6, 12, 30} : Finset ℕ), EvenBound ι p (fun m => (k2 p m : ℝ)) 31

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def n2 (g : (ι → ℝ) → ℝ) : ℝ := √(∫ y, g y ^ 2 ∂(gaussian ι))

noncomputable def G2 (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (K : ℕ) (y : ι → ℝ) : ℝ :=
  ∑ r ∈ Icc 2 (Fintype.card ι), FrK d U r K y

noncomputable def P20 (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (y : ι → ℝ) : ℝ := ∑ K ∈ range 19, FrK d U 1 K y
noncomputable def P12 (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (y : ι → ℝ) : ℝ :=
  ∑ K ∈ range 33, G2 d U K y + ∑ K ∈ Ico 19 33, FrK d U 1 K y
noncomputable def P6 (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (y : ι → ℝ) : ℝ := ∑ K ∈ Ico 33 64, GK d U K y

end Mldsa.LawG.Num
