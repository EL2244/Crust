import Refine.MoulinHelpedSealed.Layer.Proof.Inner
import Refine.MoulinHelpedSealed.Layer.Proof.Model
import Refine.MoulinHelpedSealed.Layer.Proof.Start
/-! # The lemmas on the translated layer, in one record

The folder holds steps of the proof and no claim. They speak of the wrappers of moulin-majority, and the fields starts and keying serve no bound here. -/
noncomputable section
namespace Refine.HelpedLayer
open MoulinHelped Common moulin_majority

/-- The claims on party i, with its pair keys and its hedge. The field last of BatchClaim seals a last message on a given channel. -/
structure PartyClaim {G : Setup} (R : Reading G) (i : Party G) (keys : Party G → Dig) (hedge : Dig) : Prop where
  layer : LayerClaim R i keys hedge
  starts : StartClaim R i keys hedge
  batch : ∀ (P : Type) (I : prepare.Program P), BatchClaim R i keys hedge I ∧ InnerClaim R i keys hedge I
  keying : KeyingClaim R i keys hedge
theorem party_claim (hw : System.Platform.numBits = 64) {G : Setup} (R : Reading G) (i keys hedge) : PartyClaim R i keys hedge :=
  have L := layer_claim hw; have B {P} (I : moulin_majority.prepare.Program P) := batch_claim L I
  ⟨L, start_claim hw L, fun _ I => ⟨B I, inner_claim hw (B I)⟩, keying_claim L⟩
end Refine.HelpedLayer
