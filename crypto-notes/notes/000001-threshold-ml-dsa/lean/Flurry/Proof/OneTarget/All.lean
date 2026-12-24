import Flurry.Proof.All
import Flurry.Proof.FiguresQuantum
import Flurry.Proof.OneTarget.Leaks
import Flurry.Proof.OneTarget.Bridge
import Flurry.Proof.OneTarget.End
import Flurry.Proof.OneTarget.Figures
import Flurry.Proof.OneTarget.Solvers
import Flurry.Proof.OneTarget.Sampled
/-! # One target for all keys: the steps, gathered -/
namespace Flurry.OneTarget
theorem idealBound : IdealBound := idealBound_of steps (leaks keeping) bridge (ends keeping)
end Flurry.OneTarget
