import Target.ShuffleSmall
import Target.ThinList
/-! The computed thresholds fit. -/
namespace MlDsa.Target
open Skel Quant
open Cnt (Key)
open FinSum (card)
attribute [local irreducible] FinSum.card Problems.unifT FinSum.FinT.elems inj drawn binomial fromTable Dist.map thresholds

theorem known_steps : Thresholds known := by
  rw [show known = listed trials (63 * 2 ^ 19) (2 ^ 19) 1088 1107 from funext fun i => by rw [known, table, thresholds_get]]
  exact listed_steps (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- **From uniform tables alone.** -/
theorem fits_known : Fits (small known) (81 / 40) := fits_small known_steps
end MlDsa.Target
