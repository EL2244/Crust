import MoulinUnaided.Proof.Whole.Committees.WideNameBase
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset
open _root_.Common (ofCoins Leaves)
open _root_.Common (Layer Nothing)
open Moulin.Proof.Late (Tracks)
open MoulinUnaided.Whole.Pairwise.Pads (Makes)
variable {G : Setup} {T : Kinds} {α β γ I Q₀ Q : Type} {R₀ : Q₀ → Type} {N : Hosts G} {B : Net G T I R₀}
  {Λ : Layer I R₀ α (Public N) Nothing Bool} {S : Sight B Λ.σ}

structure Begins (B : Net G T I R₀) (S : Sight B Λ.σ) (began : Λ.σ → ℕ → Prop) : Prop where
  host : ∀ x z, Leaves (fun r => ∀ c, began z c → began r.2 c) (Λ.host x z)
  refit : ∀ x t n π r z c, began z c → began (S.refit x t n π (r, z)).2 c
  once : ∀ x m z, Leaves (fun r => ∀ a ∈ r.1, a.step matches .first .. → Leaves (fun y => (∃ n d x, y.1.1.2 = .echo n d x) →
    ¬ began r.2 a.run ∧ began y.2 a.run) ((ofCoins (B.go x 0 m)).serve Λ.host r.2)) ((ofCoins (B.aim x m)).serve Λ.host z)
variable {began : Λ.σ → ℕ → Prop} (hB : Begins B S began)
abbrev St (B : Net G T I R₀) (Λ : Layer I R₀ α (Public N) Nothing Bool) := B.μ × Λ.σ × Vault N T
def Moved (began : Λ.σ → ℕ → Prop) (w : St B Λ) (n : ℕ) (w' : St B Λ) (s : Finset (Known G T)) : Prop :=
  s ⊆ w'.2.2.named ∧ #w'.2.2.named ≤ #w.2.2.named + n ∧ ∀ c, began w.2.1 c → began w'.2.1 c
include hB
theorem leaves_below (p : Prog Q₀ R₀ β) (z) : Leaves (fun r => ∀ c, began z c → began r.2 c) (p.serve Λ.host z) := by
  induction p generalizing z with
  | ret b => exact fun _ => id
  | draw q g ih => exact fun b => ih b z
  | ask x g ih => exact Hop.leaves_bind (hB.host x z) fun r u => leaves_imp (ih r.1 r.2) fun _ v c e => v c (u c e)
def Counted (began : Λ.σ → ℕ → Prop) (u : Notes N T) (w : St B Λ) (s : Finset (Known G T)) : Prop :=
  s ⊆ w.2.2.named ∧ ∃ spent, Fresh u.owned spent (began w.2.1) ∧ #w.2.2.named ≤ #spent
omit hB in
theorem wt_ring {u : Notes N T} {spent b} (h : Fresh u.owned spent b) (c) {p : Party G → Lay B N β}
    (hp : ∀ i, Wt pairing (p i) (if ∃ s, u.own c i = some (.inl s) then 1 else 0)) : Wt pairing (family p) #(mine u.owned c) := by
  refine .map _ ((Wt.sum (n := fun i => if ∃ s, u.own c ((Fintype.equivFin _).symm i) = some (.inl s) then 1 else 0)
    fun i => hp _).mono ?_)
  rw [Equiv.sum_comp (Fintype.equivFin _).symm fun i => if ∃ s, u.own c i = some (.inl s) then 1 else 0, ← card_filter]
  refine card_le_card_of_forall_subsingleton (fun i t => ∃ s, u.own c i = some (.inl s) ∧ s.slot = t) (fun i hi => ?_)
    fun t _ i hi i' hi' => ?_
  · obtain ⟨s, e⟩ := (mem_filter.1 hi).2
    exact ⟨s.slot, mem_filter.2 ⟨mem_univ _, i, s, e, rfl⟩, s, e, rfl⟩
  · obtain ⟨s, e, z⟩ := hi.2
    obtain ⟨s', e', z'⟩ := hi'.2
    exact (h.one _ _ _ _ _ _ e e' (z.trans z'.symm)).2
end MoulinUnaided.Whole.Pairwise.OnHosts
