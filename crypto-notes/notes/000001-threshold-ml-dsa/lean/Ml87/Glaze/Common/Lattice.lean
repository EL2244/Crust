import Ml87.Common.Dist
-- A copy of `Common.Lattice`, cut to what is used here, with no constant changed.
/-! # Discrete Gaussians on integer vectors

A precision matrix is the inverse of a covariance matrix. The claims read `indep`, `gaussVec`, `form` and `gaussMat`. The definitions `PD`, `Below` and `schur` serve proofs alone. -/
noncomputable section
namespace Common
open Finset Matrix
open scoped ENNReal
variable {ι β : Type} [Fintype ι]

/-- Independent draws, one from `p i` for each index `i` of a finite type. -/
def indep (p : ι → PMF β) : PMF (ι → β) :=
  (each (Fintype.card ι) fun k => p ((Fintype.equivFin ι).symm k)).map (· ∘ Fintype.equivFin ι)
/-- Independent discrete Gaussian coordinates of widths `σ i` and centre 0. -/
def gaussVec (σ : ι → ℝ) : PMF (ι → ℤ) := indep fun i => gauss (σ i)

namespace Lattice
/-- The quadratic form `x ⬝ P x`. -/
def form (P : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := x ⬝ᵥ P *ᵥ x
/-- A symmetric positive definite matrix. -/
structure PD (P : Matrix ι ι ℝ) : Prop where
  symm : P.IsSymm
  pos : ∀ x, x ≠ 0 → 0 < form P x
/-- `P ≤ diag(1/dᵢ²)`. Equivalently, the covariance `P⁻¹` is at least `diag(dᵢ²)`: the distribution is at least as wide,
in every direction, as independent coordinates of widths `dᵢ`. -/
def Below (P : Matrix ι ι ℝ) (d : ι → ℝ) : Prop := ∀ x, form P x ≤ ∑ i, x i ^ 2 / d i ^ 2
/-- The Gaussian weight of the integer vector `z`. -/
def wt (P : Matrix ι ι ℝ) (c : ι → ℝ) (z : ι → ℤ) : ℝ≥0∞ := .ofReal (Real.exp (-form P (fun i => z i - c i) / 2))
open Classical in
/-- The discrete Gaussian of precision `P` and centre `c`. For a positive definite `P` the sum of the weights is finite. -/
def gaussMat (P : Matrix ι ι ℝ) (c : ι → ℝ) : PMF (ι → ℤ) :=
  if h : tsum (wt P c) ≠ 0 ∧ tsum (wt P c) ≠ ⊤ then .normalize (wt P c) h.1 h.2 else pure 0

/-- The Schur complement of the first diagonal entry: the precision of the other coordinates once the first is summed out. -/
def schur {n : ℕ} (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => P i.succ j.succ - P i.succ 0 * P 0 j.succ / P 0 0
end Lattice
end Common
