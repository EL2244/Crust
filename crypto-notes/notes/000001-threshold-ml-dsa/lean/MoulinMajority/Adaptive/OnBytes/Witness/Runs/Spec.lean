import MoulinMajority.Adaptive.OnBytes.Witness.Path
/-! # Runs on the wire with falls

These claims show that the wire of the game with falls carries a resharing and, in `SignSpec`, a batch and a signing session to their ends. So some run
passes the refusal at the first reply of a resharing. The setups meet the sizes of the bounds.

Limits. Each witness chooses the setup, the kit, the table and the draws, so it bounds no chance from below. The KEM is a toy whose ciphertext holds its
secret, and each committee has three parties. In the proofs all pair keys and tags are 0, the PRF ignores its key, and all parties of a run have one nonce.
All 24 ciphertexts of the resharing are one string, so the run tells no pairs apart and says nothing on the agreement of keys. There the matrix, the key,
the masks and the coin are 0, and each new party stores the sum that was sent in the clear. The claim does not tie the new shares to the key, and the
digest in it fixes no direction between the two records. No claim counts the moves of a run or says that the caps hold at its end. Nobody falls before the
end of a run, so no path has a fallen party that goes on speaking, or a run that goes on after a fall. The proofs run no packed batch. -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Witness.Runs
open Classical Finset Function Shared.Games Moulin.Proof Common

/-- A key generation on one committee and a resharing toward another reach a state in which nobody has fallen, each party of the first committee holds
the record of the key, and each party of the second holds a record of the same key from its run of the resharing. From there the host of each new
party can fall, and the fall shows a share under this record. -/
def Reshares : Prop := ∃ (G : Setup) (k : Kit G) (g : Tab k) (pk : Party G → Bytes) (s : St k) (key : KeyInfo) (ρ no : ℕ),
  k.Ok ∧ (∀ M ≤ 2 ^ 72, Sized G (moves k M)) ∧ Fair k g ∧ Reached k g pk s ∧ s.wire.fallen = ∅ ∧ ρ ≠ key.committee ∧ (G.members key.committee).Nonempty ∧ (G.members ρ).Nonempty ∧
  (∀ j ∈ G.members key.committee, ∃ x ∈ s.wire.stored, x.1 = j ∧ x.2.2.1 = key) ∧
  ∀ j ∈ G.members ρ, let key' : KeyInfo := { key with runNo := no, committee := ρ }
    (∃ x ∈ s.wire.stored, ∃ l ∈ s.wire.links, x.1 = j ∧ x.2.2.1 = key' ∧ l.party = j ∧ l.task = .reshare (G.members key.committee) key ρ ∧ x.2.1 = l.digest) ∧
    ∃ y s', Answers k g s (.fall (k.host j)) (some y) s' ∧ ∃ x ∈ y.2, x.1 = j ∧ ∃ v, (key', v) ∈ x.2.2
end MoulinMajority.Adaptive.OnBytes.Witness.Runs
