import Refine.SeedEngine.Proof.Fields.Basis
import Refine.SeedEngine.Proof.Fields.Primes
/-! # x has the order 2^256 - 1, so K is a field -/
noncomputable section
namespace Refine.SeedEngine.Proof.Rings
open Finset

theorem genPow_all : genPow (2 ^ 256 - 1) = 1 := by decide +kernel
theorem genPow_parts : ∀ s ∈ factors, genPow ((2 ^ 256 - 1) / s) < 2 ^ 256 ∧ genPow ((2 ^ 256 - 1) / s) ≠ 1 := by decide +kernel

theorem gen_pow_all : gen ^ (2 ^ 256 - 1) = 1 := by rw [← digits_genPow, genPow_all, digits_one]

theorem _root_.Refine.SeedEngine.Proof.order_gen : orderOf gen = 2 ^ 256 - 1 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide +kernel) gen_pow_all fun p hp hd e => ?_
  have h := genPow_parts p (mem_of_prime_dvd hp factors_prime (factors_prod ▸ hd))
  exact h.2 (digits_gen_inj h.1 (by decide +kernel) (by rw [digits_genPow, e, digits_one]))

/-- In a finite ring with an element of the order n, one less than the number of elements, all other than zero are its powers. -/
theorem eq_pow_of_order {R : Type} [CommRing R] [Nontrivial R] {g : R} {n : ℕ} (hn : 0 < n) (hg : orderOf g = n)
    (hc : Nat.card R = n + 1) {y : R} (hy : y ≠ 0) : ∃ i, g ^ i = y := by
  classical
  have : Finite R := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite R
  have one : g ^ n = 1 := hg ▸ pow_orderOf_eq_one g
  have sub : (range n).image (g ^ ·) ⊆ univ.erase 0 := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact mem_erase.2 ⟨((IsUnit.of_pow_eq_one one hn.ne').pow i).ne_zero, mem_univ _⟩
  have inj : Set.InjOn (g ^ ·) (range n : Set ℕ) := by
    rw [coe_range, ← hg]; exact pow_injOn_Iio_orderOf
  have all := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injOn inj, card_range, card_erase_of_mem (mem_univ _), card_univ, ← Nat.card_eq_fintype_card, hc]; simp)
  obtain ⟨i, -, e⟩ := mem_image.1 (all ▸ mem_erase.2 ⟨hy, mem_univ y⟩)
  exact ⟨i, e⟩

theorem eq_gen_pow {y : K} (hy : y ≠ 0) : ∃ i, gen ^ i = y :=
  eq_pow_of_order (n := 2 ^ 256 - 1) (by decide +kernel) order_gen (card_K.trans (by decide +kernel)) hy

theorem isUnit_K {y : K} (hy : y ≠ 0) : IsUnit y := by
  obtain ⟨i, rfl⟩ := eq_gen_pow hy
  exact (IsUnit.of_pow_eq_one gen_pow_all (by decide +kernel)).pow i

theorem _root_.Refine.SeedEngine.Proof.isField_K : IsField K :=
  ⟨exists_pair_ne K, mul_comm, fun h => (isUnit_K h).exists_right_inv⟩

theorem pow_units_K {y : K} (hy : y ≠ 0) : y ^ (2 ^ 256 - 1) = 1 := by
  obtain ⟨i, rfl⟩ := eq_gen_pow hy
  rw [← pow_mul, mul_comm, pow_mul, gen_pow_all, one_pow]

theorem _root_.Refine.SeedEngine.Proof.pow_card_K (y : K) : y ^ 2 ^ 256 = y := by
  have e : 2 ^ 256 = 2 ^ 256 - 1 + 1 := by decide +kernel
  rw [e, pow_succ]
  by_cases hy : y = 0
  · rw [hy, mul_zero]
  · rw [pow_units_K hy, one_mul]

end Refine.SeedEngine.Proof.Rings
