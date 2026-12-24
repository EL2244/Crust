import MoulinMajority.Witness.OnBytes.Spec
import MoulinMajority.Witness.PackedOnBytes.Spec
/-! # A packed batch on bytes runs to its commit point

Five honest parties, four attempts, two slots and three signers. The witness chooses the kit, the table and the
replies. -/
open MoulinMajority.ByteMove.Wit
noncomputable section
namespace MoulinMajority.ByteMove.PkWit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.ByteMove.Wit
variable {G : Setup}

def helpers (ρ : ℕ) (key : KeyInfo) : Finset (Party G) := G.members ρ \ (packedOn (G := G) ρ key).signers

def Passes : Prop := ∃ (G : Setup) (k : Kit G) (g : Wit.Tab k) (pk : Party G → Bytes) (s₁ s₂ : St k)
    (calls : List (Σ x : ByteMove G, x.Reply)) (ρ : ℕ) (key : KeyInfo) (c : Party G → ℕ),
  k.Ok ∧ Fair k g ∧ Reached k g pk s₁ ∧ Wit.Path k g s₁ calls s₂ ∧ #(G.members ρ) = 5 ∧ Disjoint (G.members ρ) G.corrupt ∧
  (packedOn (G := G) ρ key).Ok ∧
  (∀ x ∈ calls, ∃ (c' : ℕ) (common private' y : Bytes), x = ⟨.reply c' common private', some y⟩) ∧
  (∀ j ∈ G.members ρ, ∃ l, s₁.1.1.links[c j]? = some l ∧ l.party = j ∧ l.task = packedOn ρ key ∧ l.attempts = 0 ∧ l.n = 16 ∧ l.isOpen) ∧
  (∀ j ∈ (packedOn (G := G) ρ key).signers, ∃ l e, s₂.1.1.links[c j]? = some l ∧ l.party = j ∧
    l.task = (packedOn ρ key).afterCommit ∧ l.attempts = 0 ∧ l.n = 17 ∧ l.runBelow = .inr e ∧ l.isOpen ∧ l.fields = [.batched "load" (false, 2816)]) ∧
  (∀ i ∈ helpers (G := G) ρ key, ∃ l, s₂.1.1.links[c i]? = some l ∧ l.party = i ∧ l.task = packedOn ρ key ∧ l.attempts = 0 ∧
    l.n = 17 ∧ l.isOpen = false ∧ l.fields = [.echo "locked" l.task.partyList (Packed.holders l.task true)]) ∧
  (∀ i ∈ helpers (G := G) ρ key, ∃ common private' y,
    (⟨.reply (c i) common private', some y⟩ : Σ x : ByteMove G, x.Reply) ∈ calls ∧
    y.length = 32 * #(packedOn (G := G) ρ key).signers) ∧
  (∀ i ∈ helpers (G := G) ρ key, ∃ l y s', s₁.1.1.links[c i]? = some l ∧ l.seeds = [] ∧
    Answers k g s₁ (.abort (c i)) (some y) s' ∧ y.length = 64 * (l.task.partners l.party).length) ∧
  ∀ i ∈ helpers (G := G) ρ key, ∀ r s', Answers k g s₂ (.abort (c i)) r s' → r = none
end MoulinMajority.ByteMove.PkWit
