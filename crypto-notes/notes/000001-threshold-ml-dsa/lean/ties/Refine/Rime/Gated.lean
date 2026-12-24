import Refine.Rime.Proof.Gated.Top
import Refine.Rime.Proof.Bodies
import Refine.Rime.Proof.CombineModel
import Refine.Rime.Proof.Judged
import Refine.Rime.Proof.Unique
import Refine.Rime.Witness.GatedWhole
import Refine.Rime.Witness.GatedForges
import Refine.Rime.Witness.GatedReach
/-! # The crate rime computes the model of Rime with bound sessions -/
namespace Rime.Tie.Gated
/-- With bound sessions the calls give the replies, states and refusals of the model of this option, and its static bounds hold
for the code on random oracles. -/
theorem refines : Claims := ⟨fun b m => have : Gates := ⟨b, m⟩; ⟨claim, Tie.unique, Tie.judged, Combine.assembles⟩, bodies_meet⟩
/-- Honest parties and the coordinator run from key generation to a signature, a session in the game ends in a signature with a
chance above zero, the premises of the bounds, but for GivesUp, hold at 3 of 5 with the bodies
of F and ML-DSA-87, and a control wins the game on the code. -/
theorem witness : Witness.Runs ∧ Play.Reach.Runs ∧ (∀ [Form], Witness.Stocked) ∧ Witness.Wins :=
  ⟨Witness.runs fun b m => (refines.1 b m).1.1, Play.Reach.runs fun b m => ⟨(refines.1 b m).1.1, (refines.1 b m).1.2.1⟩, Witness.stocked bodies_meet,
    Witness.wins (@refines.1 Witness.mode rfl nofun).1.2.2.1 (@refines.1 Witness.mode rfl nofun).1.2.1⟩
end Rime.Tie.Gated
