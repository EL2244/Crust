import Gyre.Async.Proof.Arith.Base1
import Gyre.Async.Proof.Arith.Plan
open Common

noncomputable section
namespace Gyre.Async.Arith.Slot
open Classical Finset

def bits (V : Fq) : Fin 23 → Fin 2 := fun i => Fin.ofNat 2 (V.val / 2 ^ i.val)
def num (β : Fin 23 → Fin 2) : ℕ := ∑ i ∈ range 23, (nth β i).val * 2 ^ i

theorem num_eq (β : Fin 23 → Fin 2) : num β = (finFunctionFinEquiv β : ℕ) := by
  rw [finFunctionFinEquiv_apply, num, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nth, dif_pos i.2]

theorem bits_eq_iff (V : Fq) (β : Fin 23 → Fin 2) : bits V = β ↔ V.val = num β := by
  have hV : V.val < 2 ^ 23 := lt_trans (ZMod.val_lt V) (by norm_num)
  have h : bits V = finFunctionFinEquiv.symm ⟨V.val, hV⟩ := by
    funext i
    apply Fin.ext
    rw [finFunctionFinEquiv_symm_apply_val]
    rfl
  rw [h, Equiv.symm_apply_eq, num_eq, Fin.ext_iff]

theorem bits_injective : Function.Injective bits := fun V W h =>
  ZMod.val_injective q (((bits_eq_iff V _).1 h).trans ((bits_eq_iff W _).1 rfl).symm)

theorem exists_bits_iff (β : Fin 23 → Fin 2) : (∃ V, bits V = β) ↔ num β < q :=
  ⟨fun ⟨V, h⟩ => (bits_eq_iff V β).1 h ▸ ZMod.val_lt V,
    fun h => ⟨(num β : Fq), (bits_eq_iff _ _).2 (ZMod.val_natCast_of_lt h)⟩⟩

theorem sum_lt_iff (c : ℕ → ℕ) (hc : ∀ i, c i ≤ 1) :
    ∑ i ∈ range 23, c i * 2 ^ i < 8380417 ↔ ¬ (∑ i ∈ range 10, c (13 + i) = 10 ∧ ∑ i ∈ range 13, c i ≠ 0) := by
  have hp (i j : ℕ) (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h
  have h1 : ∑ i ∈ range 10, (c (13 + i) * 2 ^ (13 + i) + 2 ^ 13) ≤ ∑ i ∈ range 10, (2 ^ (13 + i) + 2 ^ 13 * c (13 + i)) :=
    sum_le_sum fun i _ => by
      have := hp 13 (13 + i) (by omega)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hc (13 + i)) with h | h <;> rw [h] <;> omega
  have h2 : ∑ i ∈ range 10, (2 ^ (13 + i) + 2 ^ 22 * c (13 + i)) ≤ ∑ i ∈ range 10, (c (13 + i) * 2 ^ (13 + i) + 2 ^ 22) :=
    sum_le_sum fun i hi => by
      have := hp (13 + i) 22 (by have := mem_range.1 hi; omega)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hc (13 + i)) with h | h <;> rw [h] <;> omega
  have h3 : ∑ i ∈ range 13, c i ≤ ∑ i ∈ range 13, c i * 2 ^ i :=
    sum_le_sum fun i _ => Nat.le_mul_of_pos_right _ (by positivity)
  have h4 : ∑ i ∈ range 13, c i * 2 ^ i ≤ ∑ i ∈ range 13, 2 ^ i :=
    sum_le_sum fun i _ => by simpa using hc i
  have h5 : ∑ i ∈ range 13, c i * 2 ^ i ≤ ∑ i ∈ range 13, 2 ^ 12 * c i :=
    sum_le_sum fun i hi => by
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (hp i 12 (by have := mem_range.1 hi; omega))
  have h6 : ∑ i ∈ range 10, c (13 + i) ≤ 10 := by simpa using sum_le_card_nsmul (range 10) _ 1 fun i _ => hc (13 + i)
  have e1 : ∑ i ∈ range 10, 2 ^ (13 + i) = 8380416 := by decide
  have e2 : ∑ i ∈ range 13, 2 ^ i = 8191 := by decide
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, e1, sum_const, card_range, smul_eq_mul] at h1 h2
  rw [e2] at h4
  rw [← mul_sum] at h5
  rw [show 23 = 13 + 10 from rfl, sum_range_add]
  omega

theorem first_factor (n : ℕ) (h : n ≤ 10) : legendreSym q (296 + n) = if n = 10 then -1 else 1 := by
  interval_cases n <;> norm_num

theorem second_factor (m : ℕ) (h : m ≤ 23) : legendreSym q (941781 + m) = if m = 23 then 1 else -1 := by
  interval_cases m <;> norm_num

theorem product_iff (top low : ℕ) (ht : top ≤ 10) (hl : low ≤ 13) :
    ¬ IsSquare ((296 + top : Fq) * (941781 + top + (13 - low))) ↔ ¬ (top = 10 ∧ low ≠ 0) := by
  have e : (296 + top : Fq) * (941781 + top + (13 - low)) =
      (((296 + top) * (941781 + (top + (13 - low) : ℕ)) : ℤ) : Fq) := by
    push_cast [Nat.cast_sub hl]
    ring
  rw [e, ← legendreSym.eq_neg_one_iff, legendreSym.mul, first_factor top ht, second_factor _ (by omega)]
  split_ifs <;> simp <;> omega

theorem not_isSquare_iff (β : Fin 23 → Fin 2) : ¬ IsSquare (slotX β) ↔ ∃ V, bits V = β := by
  have hc (i : ℕ) : (nth β i).val ≤ 1 := Nat.lt_succ_iff.1 (nth β i).2
  rw [exists_bits_iff, num, sum_lt_iff _ hc]
  refine product_iff _ _ ?_ ?_
  · simpa using sum_le_card_nsmul (range 10) _ 1 fun i _ => hc (13 + i)
  · simpa using sum_le_card_nsmul (range 13) _ 1 fun i _ => hc i

end Gyre.Async.Arith.Slot
