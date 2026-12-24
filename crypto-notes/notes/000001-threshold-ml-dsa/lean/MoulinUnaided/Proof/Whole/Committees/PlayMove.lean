import MoulinUnaided.Proof.Shared.LinkWitDig
import MoulinUnaided.Proof.Whole.Committees.PlayRun
open _root_.Common Moulin.Engine MoulinUnaided.Whole.Pairwise.OnHosts
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Lines.Over
open Classical Finset MoulinUnaided.Whole.Pairwise MoulinUnaided.Engine.Witness.Walk
open _root_.Common (ofCoins Two)
open _root_.Common (Nothing)
variable {G : Setup} {It Pad Share Long σ₀ Q α β β' γ γ' ι : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad]
  [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long]

section
variable {I : Type} {Λ : Game I R α} {B : Stack G It Pad Share Long Λ.σ R} {A : Codes G It Pad Share Long} {nb : ℕ}
  {O : (y : Empty ⊕ Λ.Z) → Two Nothing Λ.V y} {z z₁ : Book G It × Λ.σ}
theorem of_pass {x off r} (w : Walk O ((DigestLayer.game A nb Λ B).host (.pass x off) z) (r, z₁)) :
    ∃ v s, Under O Λ.host (ofCoins B.look) z.2 v s ∧ (r.2 = .nothing ∧ z₁ = (z.1, s) ∨ ∃ y o s' v' N, z.1.deed A B nb v off x = some y ∧
      Under O Λ.host (ofCoins (B.act y)) s o s' ∧ Under O Λ.host (ofCoins B.look) s' v' z₁.2 ∧ (r.2, z₁.1) = z.1.note A B v v' o N x) := by
  obtain ⟨v, s, h1, h2⟩ := under_cbind.1 (Carry.walk_game.1 w)
  refine ⟨v, s, h1, ?_⟩
  split at h2
  · obtain ⟨o, s', h3, h4⟩ := under_cbind.1 h2
    obtain ⟨v', s₃, h5, h6⟩ := under_cbind.1 h4
    obtain ⟨N, s₄, h7, h8⟩ := under_cbind.1 h6
    obtain ⟨e, e'⟩ := under_cpure.1 h8
    obtain rfl := Carry.under_unif h7
    exact .inr ⟨_, o, s', v', N, ‹_›, h3, e' ▸ h5, Prod.ext (congrArg (·.1.2) e) (congrArg (·.2) e)⟩
  · obtain ⟨e, e'⟩ := under_cpure.1 h2
    exact .inl ⟨congrArg (·.1.2) e, Prod.ext (congrArg (·.2) e) e'⟩
end
variable {B : Stack G It Pad Share Long σ₀ R} {π : Site B α n}

variable (π) (L : List (Started G)) (H : Party G → Host π.N) (P : Finset (Party G))
def sent (c : ℕ) (i : Party G) : ℕ := (L.take c).countP fun y => Keyed y.task y.seat i
structure Alike (c : ℕ) (u : Pairwise.Notes π.N₀ π.T) (u' : OnHosts.Notes π.N π.T) : Prop where
  host : u'.host = π.h
  used : ∀ i ∈ P, u'.used (H i) = sent L c i
  own : ∀ r i, u.own r i = none ∧ u'.own (wide π.l r) i = none ∨ ∃ y ∈ L[r]?, Keyed y.task y.seat i ∧
    ∃ s U, u.own r i = some (.inl s) ∧ u'.own (wide π.l r) i = some (.inl U) ∧ Match π s U
  rid : ∀ r, u'.rid (wide π.l r) = u.rid r
  run : ∀ w j, u'.rings (.inl w, j) = u.rings (.inl w, j)
  record : ∀ no j, u'.rings (.inr (wide π.l no), j) = u.rings (.inr no, j)
  out : ∀ r, wide π.l r ∈ u'.out ↔ r ∈ u.out
end MoulinUnaided.Whole.DigestLayer.Lines.Over
