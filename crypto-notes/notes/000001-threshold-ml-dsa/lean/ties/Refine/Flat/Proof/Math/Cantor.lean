import Aggregate.Outer.Statement.FieldInstances
/-! # The Cantor basis from the top down, and a row point bit by bit -/
namespace Refine.Flat
open Aggregate.Iop Aggregate.Iop.Fields

theorem cb_step {i : ℕ} (h1 : 1 ≤ i) (h : i < 64) : cb (i - 1) = cb i * cb i + cb i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← cb_succ (by omega), pow_two]
theorem cm_zero : cm 0 = 0 := by simp [cm]
theorem cm_two_pow {t : ℕ} (h : t < 64) : cm (2 ^ t) = cb t := by
  rw [cm, Finset.sum_eq_single t]
  · simp
  · intro b _ hb
    rw [Nat.testBit_two_pow_of_ne (Ne.symm hb)]; simp
  · intro hn; exact absurd (Finset.mem_range.2 h) hn

/-- Clearing the lowest set bit t. -/
theorem clear_lowest {x t : ℕ} (h : x.testBit t = true) (h' : ∀ j < t, x.testBit j = false) :
    x &&& (x - 1) = x ^^^ 2 ^ t := by
  have hm : x % 2 ^ (t + 1) = 2 ^ t := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    rcases lt_trichotomy j t with hj | hj | hj
    · rw [h' j hj]; simp; omega
    · subst hj; simp [h]
    · simp [show ¬ j < t + 1 by omega, show ¬ t = j by omega]
  obtain ⟨m, hm⟩ : ∃ m, x = 2 ^ (t + 1) * m + 2 ^ t := ⟨x / 2 ^ (t + 1), by rw [← hm, Nat.div_add_mod]⟩
  have hp : 0 < 2 ^ t := Nat.two_pow_pos t
  have hlt : 2 ^ t < 2 ^ (t + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h1 : x - 1 = 2 ^ (t + 1) * m + (2 ^ t - 1) := by omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_xor, h1, Nat.testBit_two_pow_mul_add _ (by omega),
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
  rcases lt_trichotomy j t with hj | hj | hj
  · rw [h' j hj]; simp; omega
  · subst hj; simp [h]
  · rw [if_neg (by omega), hm, Nat.testBit_two_pow_mul_add _ hlt, if_neg (by omega)]
    simp [show ¬ t = j by omega]

/-- The first set bit of a number of w bits other than zero. -/
theorem lowest {w x : ℕ} (h0 : x ≠ 0) (hx : x < 2 ^ w) : let t := (List.range w).findIdx x.testBit
    t < w ∧ x.testBit t = true ∧ ∀ j < t, x.testBit j = false := by
  intro t
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h0
  have hw : i < w := by
    by_contra c
    rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 c)))] at hi
    cases hi
  have ht : t < (List.range w).length := List.findIdx_lt_length_of_exists ⟨i, List.mem_range.2 hw, hi⟩
  refine ⟨by simpa using ht, by simpa using List.findIdx_getElem (w := ht), fun j hj => ?_⟩
  simpa using List.not_of_lt_findIdx hj

theorem cm_lowest {x : ℕ} (h0 : x ≠ 0) (hx : x < 2 ^ 64) :
    cm x = cb ((List.range 64).findIdx x.testBit) + cm (x &&& (x - 1)) := by
  obtain ⟨h1, h2, h3⟩ := lowest h0 hx
  rw [clear_lowest h2 h3, cm_xor, cm_two_pow h1, add_comm (cm x), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

end Refine.Flat
