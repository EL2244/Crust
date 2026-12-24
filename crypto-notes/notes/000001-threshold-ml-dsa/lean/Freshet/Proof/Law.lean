import Freshet.Proof.Decode
/-! # Lemma 1: the distribution of a dealt polynomial

The honest base rows enter the dealt polynomial through an injective linear map. Moving them by the difference of two
dealings with the same rows at the corrupt base parties moves one dealt polynomial to the other, so the two are
equally likely. -/
open Finset Polynomial
open scoped BigOperators
set_option linter.unusedSectionVars false
namespace Freshet.Locks

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {Party : Type} [Fintype Party] [DecidableEq Party]

theorem dealt_add {f : ℕ} (x : Party → F) (base : Finset Party) (r r' : Party → Fin (f + 1) → F) (a y : F) :
    dealt x base (r + r') a y = dealt x base r a y + dealt x base r' a y := by
  simp only [dealt, Pi.add_apply, evalRow_add, mul_add, Finset.sum_add_distrib]

/-- The field has at least `f + 1` elements. -/
theorem card_field (x : Party → F) (f : ℕ) (C base : Finset Party) (hs : Sizes x f C base) :
    f + 1 ≤ Fintype.card F := by
  have := card_party_lt x hs.inj hs.ne; have := hs.parties; omega

/-- Equal rows at a corrupt base party. -/
theorem rows_eq_of_atCorrupt (x : Party → F) (f : ℕ) (C base : Finset Party) (hs : Sizes x f C base)
    (rows₀ rows₁ : Party → Fin (f + 1) → F)
    (hat : atCorrupt x C (dealt x base rows₀) = atCorrupt x C (dealt x base rows₁)) :
    ∀ c ∈ C, c ∈ base → rows₀ c = rows₁ c := by
  intro c hc hcb
  have hrow := congrArg (fun m => (m ⟨c, hc⟩).1) hat
  simp only [atCorrupt] at hrow
  refine row_ext_of_agree _ _ univ ?_ fun y _ => ?_
  · rw [card_univ]; exact card_field x f C base hs
  · have := congrFun hrow y
    rwa [dealt_at_base x hs.inj f base rows₀ c hcb, dealt_at_base x hs.inj f base rows₁ c hcb] at this

theorem dealtLaw_core : DealtLaw (F := F) (Party := Party) := by
  intro x f C base hs ρ rows₀ rows₁ hat
  have hagree := rows_eq_of_atCorrupt x f C base hs rows₀ rows₁ hat
  let δ : Party → Fin (f + 1) → F := fun b => if b ∈ C then 0 else rows₁ b - rows₀ b
  let g : (Party → Fin (f + 1) → F) → F → F → F := fun h => dealt x base (fun b => if b ∈ C then ρ b else h b)
  have hδ : ∀ a y, dealt x base δ a y = dealt x base rows₁ a y - dealt x base rows₀ a y := by
    intro a y
    simp only [dealt, ← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun b hb => ?_
    congr 1
    by_cases hbC : b ∈ C
    · simp [δ, hbC, hagree b hbC hb, evalRow_zero]
    · simp [δ, hbC, evalRow_sub]
  have hshift : ∀ h, g (h + δ) = fun a y => g h a y + (dealt x base rows₁ a y - dealt x base rows₀ a y) := by
    intro h; funext a y
    have e : (fun b => if b ∈ C then ρ b else (h + δ) b) = (fun b => if b ∈ C then ρ b else h b) + δ := by
      funext b; by_cases hbC : b ∈ C <;> simp [δ, hbC]
    simp only [g]
    rw [e, dealt_add, hδ]
  have hiff : ∀ h, (dealt x base rows₁ = g (h + δ)) ↔ (dealt x base rows₀ = g h) := by
    intro h
    rw [hshift h]
    constructor
    · intro e; funext a y; have := congrFun (congrFun e a) y; linear_combination this
    · intro e; funext a y; rw [e]; ring
  unfold dealLaw
  rw [PMF.map_apply, PMF.map_apply]
  conv_rhs => rw [← (Equiv.addRight δ).tsum_eq]
  refine tsum_congr fun h => ?_
  simp only [Equiv.coe_addRight, PMF.uniformOfFintype_apply]
  split_ifs with h0 h1 h1
  · rfl
  · exact absurd ((hiff h).2 h0) h1
  · exact absurd ((hiff h).1 h1) h0
  · rfl

end Freshet.Locks
