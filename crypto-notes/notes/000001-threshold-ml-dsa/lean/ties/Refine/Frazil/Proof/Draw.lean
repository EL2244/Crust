import Refine.Frazil.Proof.Draw.Fits
import Refine.Frazil.Proof.Draw.Slot
/-! # The claims on draw.rs -/
namespace Refine.Frazil.Proof

theorem moduli_holds : Moduli := Draw.moduli_holds
theorem ringWeights_holds : RingWeights := Draw.ringWeights_holds
theorem draws_holds : Draws := fun _ _ R k p o rid without hk hp hs ho => by
  have := Draw.batch_spec R k p o rid without ⟨R.words, hk, hp.toTabled, hs, fun c => absurd c hp.loose⟩ ho
  rwa [hp.late, show Draw.gar p o.turn.val = garblers p o.turn.val from funext fun _ => if_neg hp.loose] at this
theorem drawsSigned_holds : DrawsSigned := fun _ _ R k p o rid without hk hp hg hs ho => by
  have := Draw.batch_spec R k p o rid without ⟨R.words, hk, hp, hs, fun _ => hg⟩ ho
  rwa [show late p = p.cheaters.val from if_pos hg.1, show Draw.gar p o.turn.val = signedGarblers p o.turn.val from funext fun _ => if_pos hg.1] at this
theorem scalings_holds : Scalings := Draw.scalings_holds

end Refine.Frazil.Proof
