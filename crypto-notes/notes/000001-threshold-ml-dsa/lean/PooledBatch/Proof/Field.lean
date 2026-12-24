import PooledBatch.Statement.Lines
/-! # The field and the points of the specification -/
noncomputable section
namespace PooledBatch
open Classical Finset Polynomial Function IntermediateField

theorem prime_P : P.Prime := by
  show Nat.Prime 4721961158903181869057
  refine lucas_primality _ 3 (by reduce_mod_char) fun r hr hd => ?_
  rcases hr.dvd_mul.1 (show r ∣ 524243 * 2 ^ 53 from hd) with h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h; reduce_mod_char; decide
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h); reduce_mod_char; decide

instance : Fact P.Prime := ⟨prime_P⟩

theorem three_pow_half : (3 : ZMod P) ^ (524243 * 2 ^ 52) = -1 := by
  have h : (3 : ZMod 4721961158903181869057) ^ 2360980579451590934528 = -1 := by reduce_mod_char
  exact h

theorem neg_one_ne_one : (-1 : ZMod P) ≠ 1 := by
  show (-1 : ZMod 4721961158903181869057) ≠ 1
  reduce_mod_char; decide

theorem three_not_square (b : ZMod P) : b ^ 2 ≠ 3 := fun h => by
  have hb : b ≠ 0 := by
    rintro rfl
    have h3 := three_pow_half
    rw [← h, ← pow_mul, zero_pow (by norm_num)] at h3
    simp at h3
  have h1 : b ^ (2 * (524243 * 2 ^ 52)) = 1 := ZMod.pow_card_sub_one_eq_one hb
  rw [pow_mul, h, three_pow_half] at h1
  exact neg_one_ne_one h1

/-- Since `-1` is a square and 3 is none, neither 3 nor `-3` is a square, and `X⁴ - 3` has no factor. -/
theorem irreducible_quartic : Irreducible (X ^ 4 - C 3 : (ZMod P)[X]) := by
  refine X_pow_mul_sub_C_irreducible (n := 2) (m := 2) (X_pow_sub_C_irreducible_of_prime Nat.prime_two three_not_square) ?_
  intro E _ _ x hx
  have hi : IsIntegral (ZMod P) x := not_not.mp fun h => by
    simpa only [degree_zero, degree_X_pow_sub_C Nat.two_pos, WithBot.natCast_ne_bot] using
      congr_arg degree (hx.symm.trans (dif_neg h))
  refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => ?_
  have hn : Algebra.norm (ZMod P) b ^ 2 = -3 := by
    rw [← map_pow, hb, ← adjoin.powerBasis_gen hi, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
    simp [minpoly_gen, hx]
  refine three_not_square (3 ^ (524243 * 2 ^ 51) * Algebra.norm (ZMod P) b) ?_
  rw [mul_pow, hn, ← pow_mul, show 524243 * 2 ^ 51 * 2 = 524243 * 2 ^ 52 by norm_num, three_pow_half]
  ring

/-- The generator of the group of `N` points. -/
def generator (N : ℕ) : ZMod P := 3 ^ ((P - 1) / N)

theorem orderOf_generator {k : ℕ} (hk : k ≤ 52) : orderOf (generator (2 ^ (k + 1))) = 2 ^ (k + 1) := by
  have e : (P - 1) / 2 ^ (k + 1) * 2 ^ k = 524243 * 2 ^ 52 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = 52 - j := ⟨52 - k, by omega⟩
    have : P - 1 = 524243 * 2 ^ (52 - (52 - j)) * 2 ^ (52 - j + 1) := by
      rw [mul_assoc, ← pow_add, show 52 - (52 - j) + (52 - j + 1) = 53 by omega]; rfl
    rw [this, Nat.mul_div_cancel _ (by positivity), mul_assoc, ← pow_add, show 52 - (52 - j) + (52 - j) = 52 by omega]
  have h : generator (2 ^ (k + 1)) ^ 2 ^ k = -1 := by rw [generator, ← pow_mul, e, three_pow_half]
  refine orderOf_eq_prime_pow (p := 2) (h ▸ neg_one_ne_one) ?_
  rw [pow_succ 2 k, pow_mul, ← pow_succ 2 k, h, neg_one_sq]

theorem theField : TheField := by
  refine ⟨prime_P, irreducible_quartic, ?_⟩
  simp only [codes, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨orderOf_generator (k := 18) (by norm_num), orderOf_generator (k := 16) (by norm_num),
    orderOf_generator (k := 14) (by norm_num), orderOf_generator (k := 18) (by norm_num),
    orderOf_generator (k := 18) (by norm_num), orderOf_generator (k := 18) (by norm_num)⟩

end PooledBatch
