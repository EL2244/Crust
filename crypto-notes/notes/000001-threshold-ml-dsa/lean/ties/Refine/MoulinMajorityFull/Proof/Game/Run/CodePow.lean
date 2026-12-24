import Refine.MoulinMajorityFull.Proof.Game.Field
import Moulin.Proof.Signer.Whole.Prep
import MoulinMajority.Model.Task
open Moulin
namespace MoulinMajority.Run
open Moulin.Proof
open Common (q Fq)

def powF' {M : Type} [Monoid M] : ℕ → M → ℕ → M
  | 0, _, _ => 1
  | f + 1, x, n => if n = 0 then 1 else (if n % 2 = 1 then x else 1) * powF' f (x * x) (n / 2)

theorem powF_eq' {M : Type} [Monoid M] : ∀ (f : ℕ) (x : M) (n : ℕ), n < 2 ^ f → powF' f x n = x ^ n
  | 0, x, n, h => by
    have : n = 0 := by simpa using h
    subst this; rw [powF', pow_zero]
  | f + 1, x, n, h => by
    unfold powF'
    have hn : n / 2 < 2 ^ f := by rw [pow_succ] at h; omega
    rw [powF_eq' f (x * x) (n / 2) hn]
    conv_rhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul, sq]
    split_ifs with h0 h1
    · subst h0; simp
    · rw [h1, pow_one]
    · rw [show n % 2 = 0 by omega, pow_zero]

theorem inv_pow_sub_two {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : ZMod p) : a⁻¹ = a ^ (p - 2) := by
  by_cases ha : a = 0
  · subst ha; rw [inv_zero, zero_pow (by omega)]
  · refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_succ', show p - 2 + 1 = p - 1 by omega, ZMod.pow_card_sub_one_eq_one ha]
theorem inv_eqP (a : Fp) : a⁻¹ = powF' 64 a (P - 2) := by
  rw [powF_eq' _ _ _ (by norm_num), inv_pow_sub_two (by norm_num)]

theorem root_eq' (a s : Fp) (h1 : s * s = a) (h2 : 2 * s.val < P) : sqrtLow a = s := by
  have hr : 2 * (sqrtLow a).val < P ∧ sqrtLow a * sqrtLow a = a := by
    unfold sqrtLow
    exact Classical.epsilon_spec (p := fun s : Fp => 2 * s.val < P ∧ s * s = a) ⟨s, h2, h1⟩
  have hz : (sqrtLow a - s) * (sqrtLow a + s) = 0 := by linear_combination hr.2 - h1
  rcases mul_eq_zero.mp hz with h | h
  · exact sub_eq_zero.mp h
  · have hn : sqrtLow a = -s := eq_neg_of_add_eq_zero_left h
    by_cases hs : s = 0
    · rw [hn, hs, neg_zero]
    · have hv := ZMod.neg_val s
      rw [if_neg hs, ← hn] at hv
      have := hr.1; have := ZMod.val_lt s; omega
end MoulinMajority.Run
