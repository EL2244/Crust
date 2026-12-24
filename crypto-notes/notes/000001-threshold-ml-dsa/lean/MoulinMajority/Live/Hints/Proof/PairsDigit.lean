import MoulinMajority.Live.Hints.Proof.PairsPlan
import MoulinMajority.Live.Hints.Proof.Spread
/-! # The law of a rounded value -/
noncomputable section
namespace MoulinMajority.Live.Hints
open Common Finset Moulin.Proof Classical Shared.Games
open scoped BigOperators

theorem placeOf_dig (x : Fq) : placeOf x = dig x + 512 := by
  rw [placeOf_eq, dig, show (512 : ZMod 1024) = ((512 : ℕ) : ZMod 1024) from rfl, ← Nat.cast_add, ZMod.val_natCast]
  rfl
theorem card_dig (r : ZMod 1024) : #{x : Fq | dig x = r} = 8184 + if r = 0 then 1 else 0 := by
  have := card_place 0 (r + 512)
  simp only [add_zero, placeOf_dig, add_left_inj, add_eq_right] at this
  exact this
theorem digitLaw : DigitLaw := fun φ B hB => by
  have e : ∑ x : Fq, φ (dig x) = 8184 * ∑ r, φ r + φ 0 := by
    rw [← sum_fiberwise (s := univ) (g := dig) (f := fun x => φ (dig x))]
    have one (r : ZMod 1024) : ∑ x : Fq with dig x = r, φ (dig x) = 8184 * φ r + if r = 0 then φ r else 0 := by
      rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, card_dig, nsmul_eq_mul]
      split_ifs <;> push_cast <;> ring
    simp only [one, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, if_true]
  rw [expect_eq_sum_div_card, e, card_univ, ZMod.card]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl (hB 0)) (Nat.cast_nonneg _)
end MoulinMajority.Live.Hints
