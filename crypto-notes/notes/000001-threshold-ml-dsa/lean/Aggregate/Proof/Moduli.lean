import Mathlib
/-! # Irreducible polynomials that are written out

Modulo 2, the polynomial X^(2·3^k) + X^(3^k) + 1 is the cyclotomic polynomial of order 3^(k+1), and 2 has the greatest
order modulo 3^(k+1). Modulo a prime p, the polynomial X^l - a for a prime l has no root if a is no l-th power. -/
namespace Aggregate.Moduli
open Polynomial

theorem trinomial_eq (k : ℕ) : (X ^ (2 * 3 ^ k) + X ^ 3 ^ k + 1 : (ZMod 2)[X]) = cyclotomic (3 ^ (k + 1)) (ZMod 2) := by
  rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_three]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring
theorem trinomial_monic (k : ℕ) : (X ^ (2 * 3 ^ k) + X ^ 3 ^ k + 1 : (ZMod 2)[X]).Monic := trinomial_eq k ▸ cyclotomic.monic _ _
theorem trinomial_degree (k : ℕ) : (X ^ (2 * 3 ^ k) + X ^ 3 ^ k + 1 : (ZMod 2)[X]).natDegree = 2 * 3 ^ k := by
  rw [trinomial_eq, natDegree_cyclotomic, Nat.totient_prime_pow_succ Nat.prime_three, mul_comm]
theorem order_two (k : ℕ) : orderOf (2 : ZMod (3 ^ (k + 1))) = 2 * 3 ^ k := by
  have four : orderOf ((2 : ZMod (3 ^ (k + 1))) ^ 2) = 3 ^ k := by
    have := ZMod.orderOf_one_add_prime Nat.prime_three (by norm_num) k
    rwa [show (1 + (3 : ℕ) : ZMod (3 ^ (k + 1))) = 2 ^ 2 by norm_num] at this
  have even : 2 ∣ orderOf (2 : ZMod (3 ^ (k + 1))) := by
    have d := orderOf_map_dvd (ZMod.castHom (dvd_pow_self 3 k.succ_ne_zero) (ZMod 3)).toMonoidHom 2
    have e : (ZMod.castHom (dvd_pow_self 3 k.succ_ne_zero) (ZMod 3)).toMonoidHom 2 = 2 := map_ofNat (ZMod.castHom _ (ZMod 3)) 2
    rwa [e, orderOf_eq_prime (p := 2) (by decide) (by decide)] at d
  rw [orderOf_pow' _ two_ne_zero, Nat.gcd_eq_right even] at four
  rw [← four, Nat.mul_div_cancel' even]
theorem trinomial_irreducible (k : ℕ) : Irreducible (X ^ (2 * 3 ^ k) + X ^ 3 ^ k + 1 : (ZMod 2)[X]) := by
  have n : ¬ 2 ∣ 3 ^ (k + 1) := fun h => absurd (Nat.prime_two.dvd_of_dvd_pow h) (by norm_num)
  refine ZMod.irreducible_of_dvd_cyclotomic_of_natDegree n (trinomial_eq k ▸ dvd_rfl) ?_
  rw [trinomial_degree, ← orderOf_units, ZMod.coe_unitOfCoprime, Nat.cast_ofNat, order_two]
theorem binomial_irreducible {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (d : l ∣ p - 1) {a : ZMod p} (h0 : a ≠ 0)
    (h : a ^ ((p - 1) / l) ≠ 1) : Irreducible (X ^ l - C a) := X_pow_sub_C_irreducible_of_prime hl fun b hb => by
  have b0 : b ≠ 0 := by rintro rfl; rw [zero_pow hl.ne_zero] at hb; exact h0 hb.symm
  exact h (by rw [← hb, ← pow_mul, Nat.mul_div_cancel' d, ZMod.pow_card_sub_one_eq_one b0])
instance : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 8257537) := ⟨by norm_num⟩
instance : Fact (Nat.Prime (2 ^ 41 - 1318911)) := ⟨by
  refine lucas_primality 2199021936641 3 (by reduce_mod_char) fun r hr hd => ?_
  have h : r ∣ 2 ^ 13 * 5 * 53687059 := by norm_num at hd ⊢; exact hd
  have h' : r = 2 ∨ r = 5 ∨ r = 53687059 := by
    rcases (Nat.Prime.dvd_mul hr).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hr).1 h with h | h
      · exact .inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h))
      · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_five).1 h))
    · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h))
  rcases h' with rfl | rfl | rfl <;> reduce_mod_char <;> decide⟩
theorem cubic_first : Irreducible (X ^ 3 - C 2 : (ZMod 8380417)[X]) :=
  binomial_irreducible Nat.prime_three (by norm_num) (by decide) (by norm_num; reduce_mod_char; decide)
theorem cubic_second : Irreducible (X ^ 3 - C 2 : (ZMod 8257537)[X]) :=
  binomial_irreducible Nat.prime_three (by norm_num) (by decide) (by norm_num; reduce_mod_char; decide)
theorem square_flat : Irreducible (X ^ 2 - C 3 : (ZMod (2 ^ 41 - 1318911))[X]) :=
  binomial_irreducible Nat.prime_two (by norm_num) (by decide)
    (by show (3 : ZMod 2199021936641) ^ 1099510968320 ≠ 1; reduce_mod_char; decide)
end Aggregate.Moduli
