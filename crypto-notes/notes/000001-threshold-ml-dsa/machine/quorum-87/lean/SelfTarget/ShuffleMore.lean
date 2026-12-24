import SelfTarget.ShuffleSmall
import SelfTarget.PermDef
import SelfTarget.ThinList
/-! The computed thresholds meet the steps, so the small shuffle with them fits. -/
namespace Threshold.Target
open Skel Quant
open Cnt (Key)
open MM (card)
attribute [local irreducible] MM.card E2E.unifT MM.FinT.elems inj drawn binomial fromTable Dist.map

theorem known_steps : Thresholds known :=
  listed_steps (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- **From uniform tables alone.** -/
theorem fits_known : Fits (small known) (81 / 40) := fits_small known_steps
end Threshold.Target
