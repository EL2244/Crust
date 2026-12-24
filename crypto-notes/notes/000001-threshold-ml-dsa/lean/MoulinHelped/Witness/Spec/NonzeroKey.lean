import MoulinHelped.Witness.Spec.FullChallenge
/-! # A run that signs with a key, a matrix and a nonce other than 0

The witness is one path of the game at one chosen table of the oracles. It bounds no chance from below: at a random
table Verify takes some other message, so the event has chance 0 there. -/
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Correct
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup}

/-- The response z is short, and Verify refuses it on the message m under each vector of hints, of any weight. -/
def Refused (g : Tables) (pk : PK) (m ct : Bytes) (z : Vec 5 Fq) : Prop :=
  size (centred z) < 524288 - 196 ∧ ∀ h, fixed g (verify hash pk m ⟨ct, z, h⟩) = .pure False
/-- The signature is valid under a key with c t1 2^13 above 2γ₂ at some place, its challenge has 49 coefficients other
than 0, the rounding parties are honest and the public part is the true one. The parties hold shares of a key s with
s2 other than 0, and the response is the sum of four terms: the parties' part of the nonce, its public part, the
offset and c s1. Verify refuses the signature on each other message, and it refuses the response less any one or more
of the four terms. -/
def Phase.Tested (v : Phase G) (g : Tables) (z : GameState G) (A : Mat) (a : PrepRun G) (o : Party G → OutputShares) (p : Pick) (σ : Sig) (ok : Prop) : Prop :=
  let pk := v.key.pk A; let y := (v.y o).1
  ok ∧ 523776 < size (centred (scale p.c fun i => ((pk.t1 i).val * 2 ^ 13 : Fq))) ∧
    #{k | p.c k ≠ 0} = 49 ∧ Disjoint a.transcript.task.rounders G.corrupt ∧ v.TruePublic z a o ∧ (∀ m ≠ v.msg, Refused g pk m σ.ct σ.z) ∧
    ∃ s, z.2.Consistent A v.key s ∧ s.2 ≠ 0 ∧ σ.z = y + offset p.k + scale p.c (modq s.1) ∧
      ∀ l ≠ [], l.Sublist [y - v.pub.1, v.pub.1, offset p.k, scale p.c (modq s.1)] → Refused g pk v.msg σ.ct (σ.z - l.sum)
/-- In the game at some table, key generation, a batch and an online phase end in a signature that is Tested. fails
gives true where its last test fails, so the test here is the negation. In the witness the three parties are honest
and the batch is not packed. It has no helper, and the phase is the one of six rounds. ExpandA gives one matrix at
each seed, 511 * 2^13 times the identity on five rows, and H is constant but for three points. At this matrix Verify
reads only the parity of a short response, so the equation of Tested pins the rest. Each half of the key has one
coefficient 1, t0 is s2 and the signature has no hint, so s2 and the hints are not tested. Each party holds s1 and the
parties' part of the nonce whole, so the weights are not tested. That part is short, as Refused forces, while a real
batch deals it uniform mod q. Both masks mod P and the sum of the rounding parties' values are 0, so the nonce and the
key open mod P. -/
def NonzeroKey : Prop := ∃ (G : Setup) (g : Tables) (z : Play G) (v : Phase G), G.Ok ∧ Reached g z ∧
  fixed g (fails v v.Completed (fun z A a o p σ ok => ¬ v.Tested g z A a o p σ ok) (z.1, z.2.1)) = .pure true
end MoulinHelped.Correct
