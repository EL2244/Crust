import Freshet.Statement.Locks
/-! # Lemma 2: one table for all full digests, and no nonce for two views -/
open Finset
namespace Freshet.Locks
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {Party : Type} [Fintype Party] [DecidableEq Party]

theorem oneTable_core : OneTable (Party := Party) := by
  intro T f C tab S S' t t' hN hC hS hS' hc hc' ht ht'
  classical
  -- Both sets lie among the honest parties, and together they exceed them.
  have hsub : S ∪ S' ⊆ univ.filter fun i => i ∉ C := by
    intro i hi
    rcases mem_union.mp hi with h | h
    · simp [hS i h]
    · simp [hS' i h]
  have hcardH : (univ.filter fun i => i ∉ C).card = Fintype.card Party - C.card := by
    rw [filter_not, card_sdiff, inter_univ, card_univ, filter_mem_eq_inter, univ_inter]
  have hU := card_le_card hsub
  rw [hcardH] at hU
  have hinter : (S ∩ S').Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have := card_union_add_card_inter S S'
    rw [hne, card_empty, add_zero] at this
    omega
  obtain ⟨i, hi⟩ := hinter
  rw [← ht i (mem_inter.mp hi).1, ← ht' i (mem_inter.mp hi).2]

theorem oneNonce_core : OneNonce := by
  intro L num hr a b x ha hb
  rcases lt_trichotomy a b with h | h | h
  · exact absurd (hr a b h x x ha hb) (lt_irrefl x)
  · exact h
  · exact absurd (hr b a h x x hb ha) (lt_irrefl x)

end Freshet.Locks
