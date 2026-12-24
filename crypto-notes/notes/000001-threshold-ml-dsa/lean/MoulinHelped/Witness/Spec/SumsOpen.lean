import MoulinHelped.Model.SumsOpen
import MoulinHelped.Witness.Spec.FullChallenge
/-! A witness for the online phase in four rounds beside a corrupt signer. -/
noncomputable section
namespace MoulinHelped.SumsOpen
open Shared.Games Moulin.Proof Common MoulinHelped.Correct
variable {G : Setup}

/-- Some moves of the game with notes lead from u to u' at the table g. -/
def Trace (g : Tables) : GameState G × List (Note G) → GameState G × List (Note G) → Prop := Relation.ReflTransGen fun u u' => ∃ x r,
  (r, u'.1) ∈ (fixed g (host (mode realHooks fun _ _ _ => pure 0) x u.1)).support ∧ u'.2 = notes u.1.2 u'.1.2 x r ++ u.2
/-- At some table the game reaches a completed phase with a corrupt signer, whose attempt is accepted and whose signature
passes the model's verifier on the public part that the honest rounding parties give. The run has two signers and one
helper, one corrupt signer, the matrix 0, a constant hash, and the challenge, the key, the public part, the pads and the
named vectors 0. The corrupt signer rounds, and its value and mask count as 0. -/
def Signs : Prop := ∃ (G : Setup) (g : Tables) (u : GameState G × List (Note G)) (b : Phase G), G.Ok ∧ Trace g (GameState.init, []) u ∧
  (b.d.task.signers ∩ G.corrupt).Nonempty ∧ fixed g (fails b.phase (b.Completed u.2) (fun z _ a o _ _ ok => ¬ (ok ∧ b.phase.TruePublic z a o)) u.1) = .pure true
end MoulinHelped.SumsOpen
