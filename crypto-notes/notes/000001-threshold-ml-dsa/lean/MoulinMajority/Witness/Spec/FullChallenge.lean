import MoulinMajority.Model.Correct
import MoulinMajority.Witness.Runs.Spec
/-! # A run that signs with a challenge of full weight -/
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Correct
open Classical Finset Shared.Games Moulin.Proof Common

/-- The public part of the nonce is the true one: the sum of the rounding parties' values plus the rounding of the nonce
modulo P less the mask. The value and the mask of a corrupt rounding party count as 0. -/
def Phase.TruePublic {G : Setup} (v : Phase G) (z : GameState G) (a : PrepRun G) (o : Party G → OutputShares) : Prop :=
  let r := rounded a.transcript.task (fun k => v.x o k - mask z.1 a.transcript v.τ k) 0
  v.pub = both (roundedSum z.1 a.transcript v.τ) + (modq r.1, modq r.2)
/-- In the game at some table, key generation, a batch and an online phase end in a valid signature on the true public
part, whose challenge has 49 coefficients other than 0. There the matrix and the key are 0, H is constant, so that
each short response is valid, and the three parties are honest. -/
def FullChallenge : Prop := ∃ (G : Setup) (g : Tables) (z : Play G) (v : Phase G), G.Ok ∧ Reached g z ∧
  fixed g (fails v v.Completed (fun z _ a o p _ ok => ¬ (ok ∧ #{k | p.c k ≠ 0} = 49 ∧ v.TruePublic z a o)) (z.1, z.2.1)) = .pure true
end MoulinMajority.Correct
