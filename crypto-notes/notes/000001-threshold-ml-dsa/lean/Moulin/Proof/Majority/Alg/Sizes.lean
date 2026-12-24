import Common.Laws
import MoulinMajority.Model.Fold
open Moulin
noncomputable section
namespace MoulinMajority.Check
open Classical Finset

theorem le_per_mul (n c : ℕ) (hc : 0 < c) : n ≤ c * ceilDiv n c := by
  have := Nat.div_add_mod (n + c - 1) c
  have := Nat.mod_lt (n + c - 1) hc
  unfold ceilDiv; omega
theorem orderOf_second {j : ℕ} (hj : j ≤ 16) : orderOf ((7 : Fp) ^ ((Moulin.P - 1) / (2 * 2 ^ j))) = 2 * 2 ^ j := by
  have hd : (Moulin.P - 1) / (2 * 2 ^ j) * (2 * 2 ^ j) = Moulin.P - 1 := by
    refine Nat.div_mul_cancel ?_
    rw [← pow_succ']
    exact (pow_dvd_pow 2 (Nat.succ_le_succ hj)).trans ⟨125706255, rfl⟩
  generalize (Moulin.P - 1) / (2 * 2 ^ j) = e at hd ⊢
  have hh : e * 2 ^ j = 8238285127680 := by
    rw [mul_left_comm] at hd
    change _ = 16476570255360 at hd
    omega
  rw [← pow_succ'] at hd ⊢
  refine orderOf_eq_prime_pow ?_ ?_
  · rw [← pow_mul, hh]
    show ¬ (7 : ZMod 16476570255361) ^ 8238285127680 = 1
    reduce_mod_char; decide
  · rw [← pow_mul, hd]
    exact ZMod.pow_card_sub_one_eq_one (by decide : (7 : ZMod 16476570255361) ≠ 0)
end MoulinMajority.Check
