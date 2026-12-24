import Ml87.Glaze.Common.Tools.GaussReject
-- A copy of a part of `Common.Tools.GaussPair` at the constants of ML-DSA-87.
/-! # Tails of the infinity norms of a Gaussian pair with two widths -/
noncomputable section
open Real Finset
open scoped ENNReal
namespace Common.Gauss
variable {m : ℕ}

variable {s1 s2 : ℝ}

/-- The infinity norms of both parts. -/
theorem size_tail₂ (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) (b1 b2 : ℕ) :
    mean (gauss₂ s1 s2) (fun x => ind (b1 < size x.1 ∨ b2 < size x.2)) ≤
      .ofReal (3584 * exp (-((b1 : ℝ) + 1) ^ 2 / (2 * s1 ^ 2))) + .ofReal (4096 * exp (-((b2 : ℝ) + 1) ^ 2 / (2 * s2 ^ 2))) := by
  refine (mean_ind_or_le _ _ _).trans (add_le_add ?_ ?_) <;> simp only [mean_gauss₂, mean_const]
  · exact (size_tail h1 b1).trans_eq (by norm_num)
  · exact (size_tail h2 b2).trans_eq (by norm_num)

end Common.Gauss
