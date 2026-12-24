import CosetLaneReadings
/-! The field and the subgroup of the page, and the two sum tests at its degrees. -/
open Polynomial Finset SubgroupSumTest
namespace MergeField

/-- Lucas's test, from a list of the prime factors of n - 1 -/
lemma lucas_list (n a : ℕ) (l : List ℕ) (h1 : (a : ZMod n) ^ (n - 1) = 1) (hl : n - 1 = l.prod)
    (hp : ∀ p ∈ l, p.Prime ∧ (a : ZMod n) ^ ((n - 1) / p) ≠ 1) : n.Prime :=
  lucas_primality n a h1 fun p hp' hd => by
    obtain ⟨b, hb, hpb⟩ := (Prime.dvd_prod_iff hp'.prime).1 (hl ▸ hd)
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp' (hp b hb).1).1 hpb
    exact (hp _ hb).2

lemma prime_36197913671 : Nat.Prime 36197913671 := by
  refine lucas_list _ 23 [2, 5, 71, 163, 312779] (by reduce_mod_char) (by norm_num) fun p hp => ?_
  have : p = 2 ∨ p = 5 ∨ p = 71 ∨ p = 163 ∨ p = 312779 := by simpa using hp
  rcases this with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

lemma prime_217187482027 : Nat.Prime 217187482027 := by
  refine lucas_list _ 3 [2, 3, 36197913671] (by reduce_mod_char) (by norm_num) fun p hp => ?_
  have : p = 2 ∨ p = 3 ∨ p = 36197913671 := by simpa using hp
  rcases this with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_36197913671, by reduce_mod_char; decide +kernel⟩

lemma prime_281474976706993 : Nat.Prime 281474976706993 := by
  refine lucas_list _ 7 [2, 2, 2, 2, 3, 3, 3, 3, 217187482027] (by reduce_mod_char) (by norm_num) fun p hp => ?_
  have : p = 2 ∨ p = 3 ∨ p = 217187482027 := by simpa using hp
  rcases this with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_217187482027, by reduce_mod_char; decide +kernel⟩

abbrev q : ℕ := 281474976706993

theorem modulus : q = 2 ^ 48 - 3663 ∧ q.Prime ∧ q % 32 = 17 ∧ q % 1296 = 1 :=
  ⟨by norm_num, prime_281474976706993, by norm_num, by norm_num⟩

instance : Fact q.Prime := ⟨modulus.2.1⟩

theorem two_not_cube (b : ZMod q) : b ^ 3 ≠ 2 := fun e => by
  have two : (2 : ZMod 281474976706993) ^ 93824992235664 ≠ 1 := by reduce_mod_char; decide +kernel
  have b0 : b ≠ 0 := by
    rintro rfl
    apply absurd e
    decide +kernel
  apply two
  have := ZMod.pow_card_sub_one_eq_one b0
  rw [show q - 1 = 3 * 93824992235664 by norm_num, pow_mul, e] at this
  exact this

instance : Fact (Irreducible (X ^ 3 - C 2 : (ZMod q)[X])) :=
  ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_three two_not_cube⟩

/-- The field F_q[t] / (t^3 - 2). -/
abbrev 𝕂 := AdjoinRoot (X ^ 3 - C 2 : (ZMod q)[X])

theorem card_field : Nat.card 𝕂 = q ^ 3 ∧ 2 ^ 14399 < Nat.card 𝕂 ^ 100 := by
  have ne : (X ^ 3 - C 2 : (ZMod q)[X]) ≠ 0 := X_pow_sub_C_ne_zero (by norm_num) _
  have := (AdjoinRoot.powerBasis ne).finite
  have e : Nat.card 𝕂 = q ^ 3 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod q), (AdjoinRoot.powerBasis ne).finrank, AdjoinRoot.powerBasis_dim,
      natDegree_X_pow_sub_C, Nat.card_zmod]
  exact ⟨e, by rw [e]; decide +kernel⟩

/-- An element of F_q of order 1296, read in the field. -/
noncomputable def ω : 𝕂 := algebraMap (ZMod q) 𝕂 (7 ^ 217187482027)

theorem ω_primitive : IsPrimitiveRoot ω 1296 := by
  have o : orderOf ((7 : ZMod 281474976706993) ^ 217187482027) = 1296 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) (by reduce_mod_char) fun p hp hd => ?_
    have : p = 2 ∨ p = 3 := by
      rcases (Nat.Prime.dvd_mul hp).1 (show p ∣ 2 ^ 4 * 3 ^ 4 from hd) with h | h
      · exact .inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h))
      · exact .inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow h))
    rcases this with rfl | rfl <;> (reduce_mod_char; decide +kernel)
  have h := IsPrimitiveRoot.orderOf ((7 : ZMod q) ^ 217187482027)
  rw [o] at h
  exact h.map_of_injective (algebraMap (ZMod q) 𝕂).injective

lemma deg_le {N D : 𝕂[X]} (hD : D ≠ 0) (hN : N.natDegree ≤ D.natDegree + 3 * (1296 - 1)) :
    N.degree < D.degree + (3 * 1296 : ℕ) := by
  rw [degree_eq_natDegree hD]
  exact degree_le_natDegree.trans_lt (by exact_mod_cast (by omega))

/-- Step 1 of Theorem 1(iv), under the degrees of Lemma 5(b). -/
theorem sent_5035 {C0 : 𝕂} {N D f : 𝕂[X]} (hD : D.Monic) (d574 : D.natDegree ≤ 574)
    (hN : N.natDegree ≤ D.natDegree + 3 * (1296 - 1)) (hf : f.degree < (3 * 1296 : ℕ))
    (V3 : (1296 : ℕ) * (f.coeff 0 + f.coeff 1296 + f.coeff (2 * 1296)) = C0)
    (false_sum : Sig ω 1296 (algebraMap _ _ N / algebraMap _ _ D) ≠ C0)
    (S : Finset 𝕂) (V4 : ∀ r ∈ S, D.eval r = 0 ∨ N.eval r / D.eval r = f.eval r) : S.card ≤ 5035 := by
  have := sent_bad_points (by norm_num) ω_primitive hD.ne_zero (deg_le hD.ne_zero hN) hf V3 false_sum S V4
  omega

/-- Proposition 15, under the same degrees. -/
theorem late_5036 {C0 : 𝕂} {N D p g0 g1 : 𝕂[X]} (hD : D.Monic) (d574 : D.natDegree ≤ 574)
    (hN : N.natDegree ≤ D.natDegree + 3 * (1296 - 1))
    (hp : p.degree < (1296 : ℕ)) (h0 : g0.degree < (1296 : ℕ)) (h1 : g1.degree < (1296 : ℕ))
    (false_sum : Sig ω 1296 (algebraMap _ _ N / algebraMap _ _ D) ≠ C0)
    (S : Finset 𝕂)
    (test : ∀ r ∈ S, D.eval r = 0 ∨ N.eval r / D.eval r = (rhs 1296 (C0 / (1296 : ℕ)) p g0 g1).eval r) :
    S.card ≤ 5036 := by
  have e : ∀ d : ℕ, d ≤ 574 → d + (d + 3 * 1296) ≤ 5036 := fun d _ => by omega
  exact (late_bad_points (by norm_num) ω_primitive hD.ne_zero (deg_le hD.ne_zero hN) hp h0 h1 false_sum S test).trans
    (e _ d574)

/-- The hypotheses of both counts hold together: 1 / Y has the sum 0, and the claim 1296 passes at r = 0 and r = 1,
with f = 1 or with p = g0 = g1 = 0. -/
theorem false_sum_passes :
    Sig ω 1296 (algebraMap _ _ (1 : 𝕂[X]) / algebraMap _ _ (X : 𝕂[X])) ≠ (1296 : ℕ) ∧
    ((1296 : ℕ) : 𝕂) * ((1 : 𝕂[X]).coeff 0 + (1 : 𝕂[X]).coeff 1296 + (1 : 𝕂[X]).coeff (2 * 1296)) = (1296 : ℕ) ∧
    rhs 1296 (((1296 : ℕ) : 𝕂) / (1296 : ℕ)) 0 0 0 = 1 ∧
    ∀ r : 𝕂, r = 0 ∨ r = 1 → (X : 𝕂[X]).eval r = 0 ∨ (1 : 𝕂[X]).eval r / (X : 𝕂[X]).eval r = (1 : 𝕂[X]).eval r := by
  have m0 := cast_ne (by norm_num) ω_primitive
  have w0 : ω ≠ 0 := ω_primitive.ne_zero (by norm_num)
  refine ⟨?_, by simp [coeff_one], by rw [div_self m0]; simp [rhs], by rintro r (rfl | rfl) <;> simp⟩
  rw [Sig_no_pole _ _ _ _ fun i _ => by rw [eval_X]; exact pow_ne_zero _ w0]
  have e : ∀ i ∈ range 1296, (1 : 𝕂[X]).eval (ω ^ i) / (X : 𝕂[X]).eval (ω ^ i) = (ω ^ i) ^ 1295 := fun i _ => by
    rw [eval_one, eval_X, div_eq_iff (pow_ne_zero _ w0), ← pow_succ, ← pow_mul, mul_comm, pow_mul,
      ω_primitive.pow_eq_one, one_pow]
  rw [sum_congr rfl e, sum_pow ω_primitive, if_neg (by norm_num)]
  exact m0.symm
end MergeField
#print axioms MergeField.modulus
#print axioms MergeField.two_not_cube
#print axioms MergeField.card_field
#print axioms MergeField.ω_primitive
#print axioms MergeField.sent_5035
#print axioms MergeField.late_5036
#print axioms MergeField.false_sum_passes
