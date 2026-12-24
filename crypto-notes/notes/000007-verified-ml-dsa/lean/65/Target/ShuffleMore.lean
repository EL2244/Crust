import Target.ShuffleSmall
import Target.ThinList
/-! The computed thresholds fit. -/
namespace MlDsa.Target
open Skel Quant
open Cnt (Key)
open FinSum (card)
attribute [local irreducible] FinSum.card Problems.unifT FinSum.FinT.elems inj drawn binomial fromTable Dist.map thresholds

theorem known_steps : Thresholds known := by
  rw [show known = listed trials (63 * 2 ^ 18) (2 ^ 18) 832 850 from funext fun i => by rw [known, table, thresholds_get]]
  exact listed_steps (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- **From uniform tables alone.** -/
theorem fits_known : Fits (small known) (51 / 40) := fits_small known_steps
end MlDsa.Target
