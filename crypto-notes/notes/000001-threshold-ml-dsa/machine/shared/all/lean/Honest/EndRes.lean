import Honest.BEnd
import Honest.FRes
import Honest.RMain
/-! Honest resharing. -/
namespace Threshold.Moulin.Hon
theorem reshare_spec : Reshare := reshare_ok E2E.Hon.engR
/-- **Honest resharing, on the program text.** -/
theorem honest_reshare : ReshareC := reshareC reshare_spec
end Threshold.Moulin.Hon
