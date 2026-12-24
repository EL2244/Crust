import MoulinUnaided.Proof.Whole.Committees.PlayMove
open _root_.Common Moulin.Engine MoulinUnaided.Whole.Pairwise.OnHosts
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Lines.Over
open Classical Finset MoulinUnaided.Whole.Pairwise MoulinUnaided.Engine.Witness.Walk
open _root_.Common (ofCoins Two)
open _root_.Common (Nothing)
variable {G : Setup} {It Pad Share Long σ₀ Q α β β' γ γ' ι : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad]
  [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long]

section
variable {I : Type} {Λ : Game I R α} {B : Stack G It Pad Share Long Λ.σ R} (A : Codes G It Pad Share Long) (nb : ℕ)
  (O : (y : Empty ⊕ Λ.Z) → Two Nothing Λ.V y) {N : Pairwise.Hosts G} (K : Kem) (pk : Party G → Bytes) (j : Party G) (t : Moulin.Engine.Task G) (name : Naming)
  (e : Given G) (u u₁ : Pairwise.Notes N (chained G It Pad Share Long)) (z z₂ : Book G It × Λ.σ)
variable {A nb O K pk j t name e u u₁ z z₂}
theorem of_book {r} (w : Walk O ((DigestLayer.game A nb Λ B).host .book z) (r, z₂)) :
    r.1 = z.1 ∧ z₂.1 = z.1 ∧ Under O Λ.host (ofCoins B.look) z.2 r.2 z₂.2 := by
  obtain ⟨v, h, e⟩ := under_cmap.1 (Carry.walk_game.1 w)
  exact ⟨congrArg (·.1.1) e, congrArg (·.2) e, (congrArg (·.1.2) e :) ▸ h⟩
end
variable {B : Stack G It Pad Share Long σ₀ R} (π : Site B α n) (L : List (Started G)) (H : Party G → Host π.N) (P : Finset (Party G))
  (ρ : ℕ)
structure Fits : Prop where
  apart : Disjoint P G.C
  host : ∀ i ∈ P, π.h i = some (H i) ∧ π.d.pk (H i) = π.dr.pk (π.N₀.host i) ∧ π.d.sk (H i) = π.dr.sk (π.N₀.host i)
  inj : ∀ i ∈ P, ∀ i' ∈ P, H i = H i' → i = i'
  small : #P ≤ 256
  tasks : ∀ y ∈ L, y.task.old ∪ y.task.new ⊆ P ∧ (∀ ρ', y.task.kind = .make ρ' → ρ' = ρ) ∧
    ∀ name, named π.one y.task name = y.named → named π.one y.task (name.1, name.2.1, 0, 0) = y.named
  route : π.route 0 ρ = some π.l
  table : ∀ c y, L[c]? = some y → ∀ s : Pairwise.Slot π.N₀, s.sender = y.seat → Keyed y.task y.seat s.receiver →
    ∃ m : Fin π.N.cap, m.val = sent L c s.receiver ∧ π.d.table (H s.receiver, m) = π.dr.table s
abbrev Site.old := Pairwise.keyed π.N₀ π.K π.nb (π.F π.d.pk) π.Γ π.see₀
abbrev Site.new := OnHosts.keyed π.N π.K ((n + 1) * π.nb) π.F π.Δ π.see
abbrev Site.high := OnHosts.Path.high (N := π.N) (Λ := π.Δ) π.T π.O
def Level (s : π.old.σ) (s' : π.new.σ) : Prop := ∃ born u', born.idxOf ρ = 0 ∧ s.1 = π.dr ∧ s' = (π.d, u', π.up born s.2.2) ∧
  Alike π L H P s.2.2.2.1.1.runs.length s.2.1 u'
end MoulinUnaided.Whole.DigestLayer.Lines.Over
