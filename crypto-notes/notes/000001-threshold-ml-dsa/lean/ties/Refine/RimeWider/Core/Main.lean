import Refine.RimeWider.Core.Proof.Hidden
import Refine.RimeWider.Core.Proof.Rows
import Refine.RimeWider.Core.Proof.Lost
import Refine.RimeWider.Core.Proof.Splits
/-! # The two lattice steps for the ramp: the theorems -/
namespace Refine.RampCore.Main

theorem hidden : Hidden := Proof.hidden
theorem released : Released := Proof.released
theorem splits : Splits := Proof.splits
theorem lost : Lost := Proof.lost released
theorem met : Met := Proof.met
theorem pinned : Pinned := Proof.pinned
theorem needed : Needed := Proof.needed

end Refine.RampCore.Main
