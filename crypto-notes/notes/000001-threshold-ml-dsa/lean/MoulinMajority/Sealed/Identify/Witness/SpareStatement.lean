import MoulinMajority.Sealed.Identify.Values
import MoulinMajority.Sealed.Identify.Witness.RunStatement
/-! # The premise on timely parties can be met

The cheaters of `Witness/RunStatement` approve a request and else only answer. They spare each party that their answer does not name. In the run
of `Passes` the second batch names process numbers in use, so each party ends with a cause there. No run ends with a request taken and no cause. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Common Common.Threshold
open MoulinMajority.Sessions (types)

/-- These cheaters spare each party that their answer does not name. -/
def Spareable : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (a : Answer G) (r : Request (types G V)) j, j ∉ a.mute → (calm D a r).Spare j
end MoulinMajority.Sealed.Identify
