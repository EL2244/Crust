import MoulinHelped.Model.CorrectFast
import MoulinHelped.Witness.Spec.FullChallenge
/-! A witness for correctness of the online phase in four rounds. -/
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Correct
open Shared.Games Moulin.Proof Common

/-- At some table of the oracles, the game reaches a complete phase whose attempt is taken and whose signature is valid,
on the true public part. -/
def CompletesFast : Prop := ∃ (G : Setup) (g : Tables) (z : Play G) (b : FastPhase G), G.Ok ∧ Reached g z ∧
  fixed g (fails b.phase b.Completed (fun z _ a o _ _ ok => ¬ (ok ∧ b.phase.TruePublic z a o)) (z.1, z.2.1)) = .pure true
end MoulinHelped.Correct
