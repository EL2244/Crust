import Graupel.Reshare.Statement.Range
noncomputable section
namespace Graupel.Reshare.Range
open Classical Finset
open scoped ENNReal

theorem rpow_pow {e : ℝ} {p q : ℕ} (he : e * q = -p) : ((2 : ℝ≥0∞) ^ e) ^ q = (2 ^ p)⁻¹ := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, he, ENNReal.rpow_neg, ENNReal.rpow_natCast]
theorem div_le_rpow (a b p q : ℕ) {e : ℝ} (hq : q ≠ 0) (he : e * q = -p) (hb : b ≠ 0) (h : a ^ q * 2 ^ p ≤ b ^ q) :
    (a : ℝ≥0∞) / b ≤ 2 ^ e := by
  rw [← ENNReal.pow_le_pow_left_iff hq, rpow_pow he, div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv,
    ENNReal.div_le_iff (by simp [hb]) (by simp), mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  exact_mod_cast h
theorem rpow_lt_div (a b p q : ℕ) {e : ℝ} (hq : q ≠ 0) (he : e * q = -p) (hb : b ≠ 0) (h : b ^ q < a ^ q * 2 ^ p) :
    (2 : ℝ≥0∞) ^ e < (a : ℝ≥0∞) / b := by
  rw [← not_le, ← ENNReal.pow_le_pow_left_iff hq, rpow_pow he, div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow,
    ← div_eq_mul_inv, ENNReal.div_le_iff (by simp [hb]) (by simp), mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (by simp) (by simp), not_le]
  exact_mod_cast h
theorem rpow_neg_nat (p : ℕ) {e : ℝ} (he : e = -p) : (2 : ℝ≥0∞) ^ e = (2 ^ p)⁻¹ := by
  rw [he, ENNReal.rpow_neg, ENNReal.rpow_natCast]
theorem real_rpow_pow {e : ℝ} {p q : ℕ} (he : e * q = p) : ((2 : ℝ) ^ e) ^ q = 2 ^ p := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), he, Real.rpow_natCast]
theorem nat_le_rpow (a p q : ℕ) {e : ℝ} (hq : q ≠ 0) (he : e * q = p) (h : a ^ q ≤ 2 ^ p) : (a : ℝ) ≤ 2 ^ e := by
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) hq, real_rpow_pow he]; exact_mod_cast h
theorem rpow_lt_nat (a p q : ℕ) {e : ℝ} (hq : q ≠ 0) (he : e * q = p) (h : 2 ^ p < a ^ q) : (2 : ℝ) ^ e < a := by
  rw [← pow_lt_pow_iff_left₀ (by positivity) (by positivity) hq, real_rpow_pow he]; exact_mod_cast h

theorem sharp_le : (65 / 4096 : ℝ≥0∞) ≤ 2 ^ (-5.839 : ℝ) := by
  simpa using div_le_rpow 65 4096 5839 1000 (e := -5.839) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem forty_le : (65 / 4096 : ℝ≥0∞) ^ 40 ≤ 2 ^ (-239 : ℝ) := by
  have := div_le_rpow (65 ^ 40) (4096 ^ 40) 239 1 (e := -239) (by norm_num) (by norm_num) (by positivity) (by decide +kernel)
  rwa [Nat.cast_pow, Nat.cast_pow, div_eq_mul_inv, ENNReal.inv_pow, ← mul_pow, ← div_eq_mul_inv] at this
theorem forty_le' : (2 : ℝ≥0∞) ^ (-239 : ℝ) ≤ 2 ^ (-233.5 : ℝ) :=
  ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
theorem byte_eq : (1 / 256 : ℝ≥0∞) = 2 ^ (-8 : ℝ) := by rw [rpow_neg_nat 8 (by norm_num), one_div]; norm_num
theorem bytes_eq : (1 / 256 : ℝ≥0∞) ^ 40 = 2 ^ (-320 : ℝ) := by
  rw [byte_eq, rpow_pow (p := 320) (by norm_num), rpow_neg_nat 320 (by norm_num)]
theorem seats_eq (k : ℕ) : (k : ℝ≥0∞) * 2 ^ (-320 : ℝ) = k / (2 ^ 320 : ℕ) := by
  rw [rpow_neg_nat 320 (by norm_num), div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat]

theorem lucas (p a : ℕ) (U L : List ℕ) (hL : L.prod = p - 1) (hU : ∀ r ∈ L, r ∈ U) (hP : ∀ r ∈ U, r.Prime)
    (h1 : (a : ZMod p) ^ (p - 1) = 1) (h2 : ∀ r ∈ U, (a : ZMod p) ^ ((p - 1) / r) ≠ 1) : p.Prime := by
  refine lucas_primality p a h1 fun r hr hd => ?_
  obtain ⟨b, hb, hrb⟩ := (Prime.dvd_prod_iff hr.prime).1 (hL ▸ hd)
  rw [(Nat.prime_dvd_prime_iff_eq hr (hP b (hU b hb))).1 hrb]
  exact h2 b (hU b hb)
theorem prime0 : Nat.Prime 232798721 := by
  refine lucas 232798721 3 [2, 5, 7, 11, 1181] [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 7, 11, 1181] (by norm_num) (by decide) (by norm_num) (by reduce_mod_char) ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> reduce_mod_char <;> decide
theorem prime1 : Nat.Prime 234572801 := by
  refine lucas 234572801 6 [2, 5, 7, 11, 17] [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 7, 7, 11, 17] (by norm_num) (by decide) (by norm_num) (by reduce_mod_char) ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> reduce_mod_char <;> decide
theorem prime2 : Nat.Prime 232207361 := by
  refine lucas 232207361 3 [2, 5, 7, 11, 19, 31] [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 7, 11, 19, 31] (by norm_num) (by decide) (by norm_num) (by reduce_mod_char) ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> reduce_mod_char <;> decide
theorem prime3 : Nat.Prime 231024641 := by
  refine lucas 231024641 3 [2, 5, 7, 11, 293] [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 7, 11, 293] (by norm_num) (by decide) (by norm_num) (by reduce_mod_char) ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> reduce_mod_char <;> decide
theorem prime4 : Nat.Prime 236346881 := by
  refine lucas 236346881 3 [2, 5, 7, 11, 109] [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 7, 11, 11, 109] (by norm_num) (by decide) (by norm_num) (by reduce_mod_char) ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> reduce_mod_char <;> decide
theorem prime5 : Nat.Prime 236938241 := by
  refine lucas 236938241 12 [2, 5, 7, 11, 601] [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 7, 11, 601] (by norm_num) (by decide) (by norm_num) (by reduce_mod_char) ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> reduce_mod_char <;> decide
theorem primes_prime (i : Fin 6) : (primes i).Prime := by
  fin_cases i
  exacts [prime0, prime1, prime2, prime3, prime4, prime5]
theorem Q6_eq : Q = 164050502856966476885512268697044973636617432048641 := by decide +kernel
theorem Q6_ge : 2 ^ 115 ≤ Q := by rw [Q6_eq]; norm_num
instance : NeZero Q := ⟨by rw [Q6_eq]; norm_num⟩
theorem rough_Q6 : Rough Q := fun p hp hd => by
  obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hd
  rw [(Nat.prime_dvd_prime_iff_eq hp (primes_prime i)).1 hi]
  exact (by decide +kernel : ∀ i, 256 < primes i) i
theorem modulus : Modulus :=
  ⟨Q6_ge, rough_Q6, primes_prime, by decide +kernel,
    (rpow_lt_nat Q 834 5 (by norm_num) (by norm_num) (by decide +kernel)).le,
    nat_le_rpow Q 8341 50 (by norm_num) (by norm_num) (by decide +kernel)⟩

end Graupel.Reshare.Range
