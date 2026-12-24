import Refine.MoulinMajority.Proof.Select.Bits
open MoulinMajority
/-! # Augmenting paths and Hall's condition -/
namespace Refine.Moulin.Plan
open Rust moulin_core moulin_majority
open Aeneas Aeneas.Std Finset Function

variable {N : ℕ → Finset ℕ} {D Z : Finset ℕ} {mo mi fr r : ℕ → ℕ} {s p : ℕ}
structure Mates (N : ℕ → Finset ℕ) (D : Finset ℕ) (mo mi : ℕ → ℕ) (p : ℕ) : Prop where
  inner : ∀ c ∈ D, mi c ∈ N c ∧ mi c ≠ p ∧ mo (mi c) = c
  outer : ∀ q, q ≠ 0 → q ≠ p → mo q ≠ 0 → mo q ∈ D ∧ mi (mo q) = q
  rest : ∀ c ∉ D, mi c = 0
def Tree (N : ℕ → Finset ℕ) (D Z : Finset ℕ) (mi fr r : ℕ → ℕ) (s k : ℕ) : Prop :=
  ∀ q ∈ Z, r q < k → q ∈ N (fr q) ∧ (fr q = s ∨ fr q ∈ D ∧ mi (fr q) ∈ Z ∧ r (mi (fr q)) < r q)

theorem Mates.free (h : Mates N D mo mi 0) (h0 : 0 ∉ D) (hp : mo p = 0) : Mates N D mo mi p where
  inner c hc := by
    obtain ⟨a, -, b⟩ := h.inner c hc
    exact ⟨a, fun e => h0 (by rw [e, hp] at b; exact b ▸ hc), b⟩
  outer q q0 _ hq := h.outer q q0 q0 hq
  rest := h.rest
theorem Mates.last (h : Mates N D mo mi p) (hs : s ∉ D) (hp : p ∈ N s) (p0 : p ≠ 0) (hN : ∀ c, 0 ∉ N c) :
    Mates N (insert s D) (update mo p s) (update mi s p) 0 where
  inner c hc := by
    rcases mem_insert.1 hc with rfl | hc
    · simp [hp, p0]
    · obtain ⟨a, b, d⟩ := h.inner c hc
      have : c ≠ s := fun e => hs (e ▸ hc)
      rw [update_of_ne this, update_of_ne b]
      exact ⟨a, fun e => hN c (e ▸ a), d⟩
  outer q q0 _ hq := by
    by_cases e : q = p
    · subst e; simp
    · rw [update_of_ne e] at hq ⊢
      obtain ⟨a, b⟩ := h.outer q q0 e hq
      have : mo q ≠ s := fun e => hs (e ▸ a)
      rw [update_of_ne this]
      exact ⟨mem_insert_of_mem a, b⟩
  rest c hc := by
    rw [mem_insert, not_or] at hc
    rw [update_of_ne hc.1]; exact h.rest c hc.2
theorem Mates.turn {c : ℕ} (h : Mates N D mo mi p) (hc : c ∈ D) (hp : p ∈ N c) :
    Mates N D (update mo p c) (update mi c p) (mi c) where
  inner d hd := by
    obtain ⟨a, b, e⟩ := h.inner c hc
    by_cases k : d = c
    · subst k; simp [hp, b.symm]
    · obtain ⟨a', b', e'⟩ := h.inner d hd
      rw [update_of_ne k, update_of_ne b']
      exact ⟨a', fun x => k (by rw [← e', x, e]), e'⟩
  outer q q0 qc hq := by
    by_cases e : q = p
    · subst e; simp [hc]
    · rw [update_of_ne e] at hq ⊢
      obtain ⟨a, b⟩ := h.outer q q0 e hq
      have : mo q ≠ c := fun x => qc (by rw [← x, b])
      rw [update_of_ne this]
      exact ⟨a, b⟩
  rest d hd := by
    have : d ≠ c := fun e => hd (e ▸ hc)
    rw [update_of_ne this]; exact h.rest d hd
theorem Tree.turn {c k : ℕ} (h : Tree N D Z mi fr r s k) (hk : r (mi c) < k) :
    Tree N D Z (update mi c p) fr r s (r (mi c) + 1) := fun q hq hr => by
  obtain ⟨a, b⟩ := h q hq (by omega)
  refine ⟨a, b.imp_right fun ⟨x, y, z⟩ => ?_⟩
  have : fr q ≠ c := fun e => by rw [e] at z; omega
  rw [update_of_ne this]; exact ⟨x, y, z⟩
theorem Tree.grow {c : ℕ} (h : Tree N D Z mi fr r s #Z) (hr : ∀ z ∈ Z, r z < #Z) (hp : p ∉ Z) (hN : p ∈ N c)
    (hc : c = s ∨ c ∈ D ∧ mi c ∈ Z) : Tree N D (insert p Z) mi (update fr p c) (update r p #Z) s #(insert p Z) ∧
    ∀ z ∈ insert p Z, update r p #Z z < #(insert p Z) := by
  have up : ∀ z ∈ Z, update r p #Z z = r z := fun z hz => update_of_ne (ne_of_mem_of_not_mem hz hp) _ _
  rw [card_insert_of_notMem hp]
  refine ⟨fun q hq _ => ?_, fun z hz => ?_⟩
  · rcases mem_insert.1 hq with rfl | hq
    · rw [update_self, update_self]
      exact ⟨hN, hc.imp_right fun ⟨x, y⟩ => ⟨x, mem_insert_of_mem y, by rw [up _ y]; exact hr _ y⟩⟩
    · obtain ⟨a, b⟩ := h q hq (hr q hq)
      rw [update_of_ne (ne_of_mem_of_not_mem hq hp), up q hq]
      exact ⟨a, b.imp_right fun ⟨x, y, z⟩ => ⟨x, mem_insert_of_mem y, by rwa [up _ y]⟩⟩
  · rcases mem_insert.1 hz with rfl | hz
    · simp
    · rw [up z hz]; have := hr z hz; omega
theorem Mates.stuck (h : Mates N D mo mi 0) (hs : s ∉ D) (hall : ∀ S ⊆ insert s D, #S ≤ #(S.biUnion N)) (h0 : 0 ∉ Z)
    (hm : ∀ z ∈ Z, mo z ≠ 0) (hN : ∀ x, (x = s ∨ ∃ z ∈ Z, mo z = x) → N x ⊆ Z) : False := by
  have out := fun z hz => h.outer z (fun e => h0 (e ▸ hz)) (fun e => h0 (e ▸ hz)) (hm z hz)
  have inj : Set.InjOn mo Z := fun a ha b hb e => by rw [← (out a ha).2, e, (out b hb).2]
  have sub : Z.image mo ⊆ D := image_subset_iff.2 fun z hz => (out z hz).1
  have h1 := hall (insert s (Z.image mo)) (insert_subset_insert _ sub)
  have h2 : (insert s (Z.image mo)).biUnion N ⊆ Z := biUnion_subset.2 fun x hx => hN x (by simpa using hx)
  rw [card_insert_of_notMem fun x => hs (sub x), card_image_of_injOn inj] at h1
  have := card_le_card h2; omega

def Joins (l : List (U8 × U8)) (c x : ℕ) : Prop := ∃ e ∈ l, (e.1.val = c ∧ e.2.val = x) ∨ (e.2.val = c ∧ e.1.val = x)
theorem hall {l : List (U8 × U8)} {U O : Finset ℕ} (hU : IsLeastCover (edges l).toFinset U)
    (hO : ∀ e ∈ l, edge e ⊆ U → Disjoint (edge e) O) (hN : ∀ c x, c ∈ U → x ∉ U → Joins l c x → x ∈ N c) :
    ∀ S ⊆ U \ endsOf (spaced (amongL l O)), #S ≤ #(S.biUnion N) := by
  intro S hS
  have hSU : S ⊆ U := hS.trans sdiff_subset
  have hcov : IsCover (edges l).toFinset ((U \ S) ∪ S.biUnion N) := by
    intro d hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hd)
    by_cases hin : edge e ⊆ U
    · obtain ⟨w, hw, hw'⟩ := not_disjoint_iff.1 (spaced_meets (l := amongL l O) (p := e)
        (List.mem_filter.2 ⟨he, by simpa using hO e he hin⟩))
      exact ⟨w, mem_inter.2 ⟨hw, mem_union_left _ (mem_sdiff.2 ⟨hin hw, fun x => (mem_sdiff.1 (hS x)).2 hw'⟩)⟩⟩
    · obtain ⟨x, hx, hxU⟩ := not_subset.1 hin
      obtain ⟨w, hw⟩ := hU.1 _ hd
      obtain ⟨hw, hwU⟩ := mem_inter.1 hw
      by_cases hwS : w ∈ S
      · refine ⟨x, mem_inter.2 ⟨hx, mem_union_right _ (mem_biUnion.2 ⟨w, hwS, hN w x hwU hxU ⟨e, he, ?_⟩⟩)⟩⟩
        have : w ≠ x := fun k => hxU (k ▸ hwU)
        rw [mem_edge] at hx hw; omega
      · exact ⟨w, mem_inter.2 ⟨hw, mem_union_left _ (mem_sdiff.2 ⟨hwU, hwS⟩)⟩⟩
  have h1 := hU.2 _ hcov
  have h2 := card_union_le (U \ S) (S.biUnion N)
  have h3 := card_sdiff_of_subset hSU
  have h4 := card_le_card hSU
  omega
end Refine.Moulin.Plan
