import Refine.Glaze.Proof.KeyCheck.Design
import Refine.Glaze.Proof.KeyCheck.OfKey
import Refine.Glaze.Proof.KeyCheck.Ripple
import Refine.Glaze.Proof.KeyCheck.Rows
/-! # The key check -/
noncomputable section
namespace Refine.Glaze.KeyCheck

theorem claim : Claim := ⟨ofKey, pads, ripples, fits, atRows⟩

end Refine.Glaze.KeyCheck
