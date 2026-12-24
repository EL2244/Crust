import Refine.MoulinUnaided.Proof.Ring.EvalsBase
/-! # The Chinese remainder theorem on the auxiliary primes -/
noncomputable section
namespace Refine.MoulinUnaided.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset
open ring.evals

/-- The product of the first k primes but number c. -/
def cof (k c : ℕ) : ℕ := ∏ j ∈ range k, if j = c then 1 else aux j
theorem fermat_two0 : (2 : ZMod 2305843009211662337) ^ 2305843009211662336 = 1 := by reduce_mod_char
theorem fermat01 : (2305843009211596801 : ZMod 2305843009211662337) ^ 2305843009211662336 = 1 := by reduce_mod_char
theorem fermat02 : (2305843009211400193 : ZMod 2305843009211662337) ^ 2305843009211662336 = 1 := by reduce_mod_char
theorem fermat_two1 : (2 : ZMod 2305843009211596801) ^ 2305843009211596800 = 1 := by reduce_mod_char
theorem fermat10 : (2305843009211662337 : ZMod 2305843009211596801) ^ 2305843009211596800 = 1 := by reduce_mod_char
theorem fermat12 : (2305843009211400193 : ZMod 2305843009211596801) ^ 2305843009211596800 = 1 := by reduce_mod_char
theorem fermat_two2 : (2 : ZMod 2305843009211400193) ^ 2305843009211400192 = 1 := by reduce_mod_char
theorem fermat20 : (2305843009211662337 : ZMod 2305843009211400193) ^ 2305843009211400192 = 1 := by reduce_mod_char
theorem fermat21 : (2305843009211596801 : ZMod 2305843009211400193) ^ 2305843009211400192 = 1 := by reduce_mod_char
theorem fermat {k c : ℕ} (hk : k ≤ 3) (hc : c < 3) (e : ℕ) : ((cof k c : ZMod (aux c)) * 2 ^ e) ^ (aux c - 1) = 1 := by
  have two : (2 : ZMod (aux c)) ^ (aux c - 1) = 1 := by
    interval_cases c
    exacts [fermat_two0, fermat_two1, fermat_two2]
  have other : ∀ j < 3, j ≠ c → (aux j : ZMod (aux c)) ^ (aux c - 1) = 1 := fun j hj ne => by
    interval_cases c <;> interval_cases j
    exacts [absurd rfl ne, fermat01, fermat02, fermat10, absurd rfl ne, fermat12, fermat20, fermat21, absurd rfl ne]
  rw [mul_pow, ← pow_mul, Nat.mul_comm e, pow_mul, two, one_pow, mul_one, cof, Nat.cast_prod, ← prod_pow]
  refine prod_eq_one fun j hj => ?_
  split
  · simp
  · exact other j (by have := mem_range.1 hj; omega) ‹_›
/-- The count of whole products that the digits y pass, as the code rounds it. -/
def excess (k : ℕ) (y : ℕ → ℕ) : ℕ := (2 ^ 123 + ∑ c ∈ range k, y c * (2 ^ 124 / aux c)) / 2 ^ 124
theorem aux_crt {k : ℕ} (hk : 0 < k ∧ k ≤ 3) {y : ℕ → ℕ} {x : ℤ} (h : ∀ c < k, y c < aux c ∧ (y c : ZMod (aux c)) * cof k c = x)
    (small : |x| ≤ cap k) : (∑ c ∈ range k, (y c : ℤ) * cof k c) - excess k y * cof k 3 = x := by
  have d : ∀ c < k, (aux c : ℤ) ∣ x - y c * cof k c := fun c hc =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (by push_cast; exact (h c hc).2)
  have near : 2 ^ 124 * excess k y ≤ 2 ^ 123 + ∑ c ∈ range k, y c * (2 ^ 124 / aux c) ∧
      2 ^ 123 + ∑ c ∈ range k, y c * (2 ^ 124 / aux c) < 2 ^ 124 * (excess k y + 1) :=
    ⟨Nat.mul_div_le .., Nat.lt_mul_div_succ _ (by positivity)⟩
  generalize excess k y = K at near ⊢
  obtain ⟨k0, k3⟩ := hk
  rw [abs_le] at small
  interval_cases k
  · have := (h 0 (by omega)).1; obtain ⟨t, ht⟩ := d 0 (by omega)
    simp [cap, cof, aux, prod_range_succ] at *
    omega
  · have := (h 0 (by omega)).1; have := (h 1 (by omega)).1
    obtain ⟨a, ha⟩ := d 0 (by omega); obtain ⟨b, hb⟩ := d 1 (by omega)
    simp [cap, cof, aux, prod_range_succ, sum_range_succ] at *
    obtain ⟨t, ht⟩ : ((2305843009211662337 : ℤ) * 2305843009211596801) ∣ x - (y 0 * 2305843009211596801 + y 1 * 2305843009211662337) :=
      IsCoprime.mul_dvd (by norm_num) ⟨a - y 1, by linarith⟩ ⟨b - y 0, by linarith⟩
    omega
  · have := (h 0 (by omega)).1; have := (h 1 (by omega)).1; have := (h 2 (by omega)).1
    obtain ⟨a, ha⟩ := d 0 (by omega); obtain ⟨b, hb⟩ := d 1 (by omega); obtain ⟨c, hc⟩ := d 2 (by omega)
    simp [cap, cof, aux, prod_range_succ, sum_range_succ] at *
    obtain ⟨t, ht⟩ : ((2305843009211662337 : ℤ) * 2305843009211596801 * 2305843009211400193) ∣
        x - (y 0 * (2305843009211596801 * 2305843009211400193) + y 1 * (2305843009211662337 * 2305843009211400193) + y 2 * (2305843009211662337 * 2305843009211596801)) :=
      IsCoprime.mul_dvd (by norm_num) (IsCoprime.mul_dvd (by norm_num)
        ⟨a - y 1 * 2305843009211400193 - y 2 * 2305843009211596801, by linarith⟩ ⟨b - y 0 * 2305843009211400193 - y 2 * 2305843009211662337, by linarith⟩)
        ⟨c - y 0 * 2305843009211596801 - y 1 * 2305843009211662337, by linarith⟩
    zify at *
    obtain ⟨n1, n2⟩ := near
    have : t + K < 1 := by linarith
    have : -1 < t + K := by linarith
    obtain rfl : t = -K := by omega
    linarith
end Refine.MoulinUnaided.Ring
