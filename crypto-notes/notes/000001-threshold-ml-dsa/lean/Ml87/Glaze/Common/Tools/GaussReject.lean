import Ml87.Glaze.Common.Tools.GaussShift
import Ml87.Glaze.Common.Tools.GaussTail
-- A copy of `Common.Tools.GaussReject`, cut to what is used here, with no constant changed.
/-! # A biased coin

The claims read `biased`. -/
noncomputable section
open Real Finset
open scoped ENNReal
namespace Common
variable {m : ℕ} {β : Type}

/-- A coin that shows true with probability `min a 1`. -/
def biased (a : ℝ≥0∞) : PMF Bool :=
  .ofFintype (fun b => if b then min a 1 else 1 - min a 1) (by simp)
theorem mean_biased (a : ℝ≥0∞) (φ : Bool → ℝ≥0∞) : mean (biased a) φ = min a 1 * φ true + (1 - min a 1) * φ false := by
  simp [mean, biased, tsum_fintype]

end Common
