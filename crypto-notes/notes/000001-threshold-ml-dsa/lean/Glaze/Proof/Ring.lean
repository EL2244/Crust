import Glaze.Statement.Verifiers

/-! # The ring of verifiers

A member is unchecked exactly when the row of `d + 1` members that starts at it lies in the coalition. -/
noncomputable section
namespace Glaze.Proof
open Finset Classical Glaze

variable {n : ℕ}

lemma cast_inj {a b : ℕ} (ha : a < n) (hb : b < n) (h : (a : ZMod n) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact h

lemma mem_before {d : ℕ} {i j : ZMod n} : j ∈ before d i ↔ ∃ t : ℕ, 1 ≤ t ∧ t ≤ d ∧ i = j + t := by
  simp only [before, mem_image, mem_Icc]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    exact ⟨t, h1, h2, by ring⟩
  · rintro ⟨t, h1, h2, rfl⟩
    exact ⟨t, ⟨h1, h2⟩, by ring⟩

lemma mem_row {f : ℕ} {i j : ZMod n} : i ∈ row f j ↔ ∃ t : ℕ, t < f ∧ i = j + t := by
  simp only [row, mem_image, mem_range]
  constructor
  · rintro ⟨t, h, rfl⟩
    exact ⟨t, h, rfl⟩
  · rintro ⟨t, h, rfl⟩
    exact ⟨t, h, rfl⟩

lemma card_row {f : ℕ} (hf : f ≤ n) (j : ZMod n) : (row f j).card = f := by
  rw [row, card_image_of_injOn, card_range]
  intro a ha b hb h
  exact cast_inj (lt_of_lt_of_le (mem_range.1 ha) hf) (lt_of_lt_of_le (mem_range.1 hb) hf) (add_left_cancel h)

lemma unchecked_iff {d : ℕ} {C : Finset (ZMod n)} {j : ZMod n} : Unchecked d C j ↔ row (d + 1) j ⊆ C := by
  constructor
  · rintro ⟨hj, h⟩ i hi
    obtain ⟨t, ht, rfl⟩ := mem_row.1 hi
    rcases Nat.eq_zero_or_pos t with rfl | h0
    · simpa using hj
    · exact h _ (mem_before.2 ⟨t, h0, by omega, rfl⟩)
  · intro h
    refine ⟨h (mem_row.2 ⟨0, by omega, by simp⟩), fun i hi => ?_⟩
    obtain ⟨t, -, ht, rfl⟩ := mem_before.1 hi
    exact h (mem_row.2 ⟨t, by omega, rfl⟩)

theorem ring : Ring := by
  intro n d _ hd
  refine ⟨fun i => ⟨?_, fun hi => ?_⟩, fun C hC j hj => ?_⟩
  · rw [before, card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
    intro a ha b hb h
    have ha := mem_Icc.1 (mem_coe.1 ha)
    have hb := mem_Icc.1 (mem_coe.1 hb)
    exact cast_inj (n := n) (by omega) (by omega) (sub_right_injective h)
  · obtain ⟨t, h1, h2, h⟩ := mem_before.1 hi
    have : ((0 : ℕ) : ZMod n) = t := by
      rw [Nat.cast_zero]; exact (add_eq_left.1 h.symm).symm
    have := cast_inj (n := n) (by omega) (by omega) this
    omega
  · have := card_le_card (unchecked_iff.1 hj)
    rw [card_row (by omega)] at this
    omega

lemma row_injective {f : ℕ} (h1 : 1 ≤ f) (hf : f < n) : Function.Injective (row (n := n) f) := by
  intro j j' h
  have hj : j ∈ row f j' := h ▸ mem_row.2 ⟨0, by omega, by simp⟩
  obtain ⟨t, ht, e⟩ := mem_row.1 hj
  rcases Nat.eq_zero_or_pos t with rfl | h0
  · simpa using e
  · exfalso
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    have hm : j - 1 ∈ row f j := h ▸ mem_row.2 ⟨u, by omega, by rw [e]; push_cast; ring⟩
    obtain ⟨s, hs, e'⟩ := mem_row.1 hm
    have : ((0 : ℕ) : ZMod n) = (s + 1 : ℕ) := by
      push_cast; linear_combination e'
    have := cast_inj (n := n) (by omega) (by omega) this
    omega

theorem ringExact : RingExact := by
  intro n f _ h1 hf
  have key : ∀ C : Finset (ZMod n), C.card = f → ∀ j, Unchecked (f - 1) C j ↔ C = row f j := by
    intro C hC j
    rw [unchecked_iff, Nat.sub_add_cancel h1]
    constructor
    · intro h
      exact (eq_of_subset_of_card_le h (by rw [hC, card_row hf.le])).symm
    · rintro rfl
      exact Subset.refl _
  refine ⟨key, ?_⟩
  have e : ((powersetCard f univ).filter fun C : Finset (ZMod n) => ∃ j, Unchecked (f - 1) C j) =
      univ.image (row f) := by
    ext C
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_image, mem_univ]
    constructor
    · rintro ⟨hC, j, hj⟩
      exact ⟨j, ((key C hC j).1 hj).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨card_row hf.le j, j, (key _ (card_row hf.le j) j).2 rfl⟩
  rw [e, card_image_of_injective _ (row_injective h1 hf), card_univ, ZMod.card]

end Glaze.Proof
