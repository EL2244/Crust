import MoulinMajority.Witness.Spec.SigningOnBytes
/-! # A resharing on bytes

Each witness chooses the setup, the kit, the table and the draws. It bounds no chance from below. -/
open Common MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.ByteMove.Wit
open Classical Finset Shared.Games Moulin.Proof MoulinMajority

/-- In the game on bytes, a key generation on one committee and a resharing toward another reach a state where each party
of the first committee holds the record of the key from its session of the key generation, and each party of the
second holds a record of the same key from its session of the resharing. In the witness each committee has three
honest parties, the streams of the resharing draw 0, and the nonces repeat. -/
def Reshares : Prop := ∃ (G : Setup) (k : Kit G) (g : Tab k) (pk : Party G → Bytes) (s : St k) (key : KeyInfo) (ρ no : ℕ),
  k.Ok ∧ Fair k g ∧ Reached k g pk s ∧ ρ ≠ key.committee ∧ (G.members key.committee \ G.corrupt).Nonempty ∧ (G.members ρ \ G.corrupt).Nonempty ∧
  (∀ j ∈ G.members key.committee \ G.corrupt, ∃ x ∈ s.1.1.stored, ∃ l ∈ s.1.1.links, x.1 = j ∧ x.2.2.1 = key ∧ l.party = j ∧ l.task = .keygen key.committee ∧ x.2.1 = l.digest) ∧
  ∀ j ∈ G.members ρ \ G.corrupt, ∃ x ∈ s.1.1.stored, ∃ l ∈ s.1.1.links, x.1 = j ∧ x.2.2.1 = { key with runNo := no, committee := ρ } ∧ l.party = j ∧
    l.task = .reshare (G.members key.committee) key ρ ∧ x.2.1 = l.digest
/-- Under approvals, a key generation on one committee and a resharing toward another run on bytes until each new party
stores, with no collision of Hash among the layer's inputs. Each old party holds the report r of the key on its disk.
Each party of the resharing spent an approval that names r and the new committee, to join it if the party is new. Each
new party holds on its disk a report of the same key, whose origin is the name in r. In the witness H is constant, so
the approval's certificate is valid, though no online phase made it. -/
def ResharesApproved : Prop := ∃ (G : Setup) (k : Kit G) (g : Tab k) (d : Hosts G) (s : St k) (old ρ of : ℕ) (r r' : Report),
  k.Ok ∧ Fair k g ∧ Gated k g (d, s) ∧ ¬ Clash (hashAt k g) d.seen ∧ ρ ≠ old ∧ (G.members old \ G.corrupt).Nonempty ∧ (G.members ρ \ G.corrupt).Nonempty ∧
  r'.rho = r.rho ∧ r'.t = r.t ∧ r'.origin = r.name ∧ (∀ j ∈ G.members old \ G.corrupt, OnDisk d s.1.2.2.2 j of r) ∧
  (∀ j ∈ G.members ρ \ G.corrupt, OnDisk d s.1.2.2.2 j of r') ∧
  ∀ j ∈ (G.members old ∪ G.members ρ) \ G.corrupt, ∃ a ∈ d.spent, a.1 = j ∧ a.2.r = r ∧ a.2.new = r'.committee ∧ (a.2.joins ↔ j ∈ G.members ρ)
end MoulinMajority.ByteMove.Wit
