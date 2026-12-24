import Glaze.Finer.Game.Proof.Generated.WireSealsPlan
import Glaze.Finer.Game.Proof.Generated.WireServiceTools
-- A copy of `Glaze.Game.Proof.Generated.WireSealsStock` for cells of 11 bits and more signers.
/-! # The uniform keys of the stock may be drawn again -/
noncomputable section
namespace Glaze.Game.Generated.Seal
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (dist dist_pure dist_bind dist_sample)
open scoped ENNReal
variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ}

theorem stocks_eq : stocks π R₀ = dist (stock π R₀) := Env.law_fixed ..
theorem mean_stocks (f : Stock π R₀ → ℝ≥0∞) :
    mean (stocks π R₀) f = mean (stocks π R₀) fun z => mean (Common.unif _) fun u => f (rekey z u) := by
  simp only [stocks_eq, stock, dist_bind, mean_bind, dist_pure, mean_pure, dist_sample, rekey, mean_const]

end Glaze.Game.Generated.Seal
