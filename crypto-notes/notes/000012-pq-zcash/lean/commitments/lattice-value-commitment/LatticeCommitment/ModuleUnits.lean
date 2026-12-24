import LatticeCommitment.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! Short nonzero elements of Z_q[X]/(X^N+1) are units when q = 5 mod 8 (after Lyubashevsky and Seiler, ePrint 2017/523). -/
open Finset BigOperators Polynomial IntermediateField

namespace FiniteLaw
universe u

theorem irred_two_pow (k : ℕ) : ∀ (K : Type u) [Field K] (i a : K), i ^ 2 = -1 →
    (∀ b : K, b ^ 2 ≠ a) → Irreducible (X ^ 2 ^ k - C a : K[X]) := by
  induction k with
  | zero => intro K _ i a _ _; simpa using irreducible_X_sub_C a
  | succ k ih =>
    intro K _ i a hi ha
    rw [pow_succ]
    apply X_pow_mul_sub_C_irreducible (X_pow_sub_C_irreducible_of_prime Nat.prime_two ha)
    intro E _ _ x hx
    have hint : IsIntegral K x := not_not.mp fun h => by
      simpa only [degree_zero, degree_X_pow_sub_C two_pos,
        WithBot.natCast_ne_bot] using congr_arg degree (hx.symm.trans (dite_eq_right h))
    refine ih _ (algebraMap K _ i) _ (by rw [← map_pow, hi]; simp) fun b hb => ?_
    apply ha (i * Algebra.norm K b)
    rw [mul_pow, ← map_pow, hb, ← adjoin.powerBasis_gen hint,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
    simp [minpoly_gen, hx, hi]

/-- If X^n - r divides y, deg y < 2n, then y_j + r y_{j+n} = 0. -/
theorem coeff_rel {K : Type*} [Field K] {n : ℕ} (r : K) (y : K[X])
    (hy : ∀ j, 2 * n ≤ j → y.coeff j = 0) (hn : 0 < n) (hd : X ^ n - C r ∣ y) {j : ℕ} (hj : j < n) :
    y.coeff j + r * y.coeff (j + n) = 0 := by
  obtain ⟨g, rfl⟩ := hd
  by_cases hg : g = 0
  · simp [hg]
  have hdeg : g.natDegree < n := by
    by_contra hc
    have hm := monic_X_pow_sub_C r hn.ne'
    have h1 := hy _ (show 2 * n ≤ ((X ^ n - C r) * g).natDegree by
      rw [hm.natDegree_mul' hg, natDegree_X_pow_sub_C]; omega)
    exact mul_ne_zero hm.ne_zero hg (leadingCoeff_eq_zero.1 h1)
  have h2 : g.coeff (j + n) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp only [sub_mul, coeff_sub, coeff_X_pow_mul', coeff_C_mul, h2, not_le.2 hj, ite_false,
    Nat.le_add_left, ite_true, Nat.add_sub_cancel]
  ring

variable {q : ℕ} [Fact q.Prime]

theorem not_fourth_root (hq : q % 8 = 5) (b : ZMod q) : b ^ 4 ≠ -1 := by
  intro h
  have hb : b ≠ 0 := by rintro rfl; simp at h
  have h1 := ZMod.pow_card_sub_one_eq_one hb
  rw [show q - 1 = 4 * (2 * (q / 8) + 1) by omega, pow_mul, h, pow_succ, pow_mul] at h1
  have h2 : ((2 : ℕ) : ZMod q) = 0 := by
    rw [neg_one_sq, one_pow] at h1
    push_cast
    linear_combination (-1 : ZMod q) * h1
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff _ _).1 h2)
  omega

/-- **Short non-zero elements of Z_q[X]/(X^(2^(k+1))+1) are units** (q prime, 5 mod 8,
2 c^2 < q for every coefficient c). -/
theorem short_isUnit (hq : q % 8 = 5) (k : ℕ) (y : ℤ[X]) (hy0 : y ≠ 0)
    (hdeg : ∀ j, 2 ^ (k + 1) ≤ j → y.coeff j = 0) (hs : ∀ j, 2 * y.coeff j ^ 2 < q) :
    IsUnit (AdjoinRoot.mk (X ^ 2 ^ (k + 1) + 1 : (ZMod q)[X]) (y.map (Int.castRingHom _))) := by
  obtain ⟨i, hi⟩ : IsSquare (-1 : ZMod q) := ZMod.exists_sq_eq_neg_one_iff.2 (by omega)
  have hi2 : i ^ 2 = -1 := by rw [sq, ← hi]
  set yq := y.map (Int.castRingHom (ZMod q)) with hyq
  have cop : ∀ r : ZMod q, r ^ 2 = -1 → IsCoprime (X ^ 2 ^ k - C r) yq := by
    intro r hr
    have hirr := irred_two_pow k (ZMod q) i r hi2 fun b hb =>
      not_fourth_root hq b (by rw [← hr, ← hb]; ring)
    refine hirr.coprime_iff_not_dvd.2 fun hd => hy0 ?_
    have key : ∀ j < 2 ^ k, y.coeff j = 0 ∧ y.coeff (j + 2 ^ k) = 0 := by
      intro j hj
      have h1 := coeff_rel r yq (fun j hj => by
        rw [hyq, coeff_map, hdeg j (by rw [pow_succ]; omega), map_zero]) (by positivity) hd hj
      simp only [hyq, coeff_map, eq_intCast] at h1
      have h2 : ((y.coeff j ^ 2 + y.coeff (j + 2 ^ k) ^ 2 : ℤ) : ZMod q) = 0 := by
        push_cast
        linear_combination ((y.coeff j : ZMod q) - r * (y.coeff (j + 2 ^ k) : ZMod q)) * h1
          + (y.coeff (j + 2 ^ k) : ZMod q) ^ 2 * hr
      have h3 := Int.eq_zero_of_dvd_of_nonneg_of_lt (by positivity)
        (by have := hs j; have := hs (j + 2 ^ k); linarith)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h2)
      constructor <;> nlinarith [sq_nonneg (y.coeff j), sq_nonneg (y.coeff (j + 2 ^ k))]
    ext j
    rcases lt_or_ge j (2 ^ k) with h | h
    · exact (key j h).1
    rcases lt_or_ge j (2 ^ (k + 1)) with h' | h'
    · have := (key (j - 2 ^ k) (by rw [pow_succ] at h'; omega)).2
      rwa [Nat.sub_add_cancel h] at this
    · exact hdeg j h'
  have fac : (X ^ 2 ^ (k + 1) + 1 : (ZMod q)[X]) = (X ^ 2 ^ k - C i) * (X ^ 2 ^ k - C (-i)) := by
    have : (C i : (ZMod q)[X]) ^ 2 = -1 := by rw [← C_pow, hi2]; simp
    rw [pow_succ, pow_mul, C_neg]
    linear_combination this
  obtain ⟨a, b, hab⟩ := (cop i hi2).mul_left (cop (-i) (by rw [neg_sq, hi2]))
  rw [← fac] at hab
  have := congrArg (AdjoinRoot.mk (X ^ 2 ^ (k + 1) + 1 : (ZMod q)[X])) hab
  rw [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, map_mul, map_one] at this
  exact IsUnit.of_mul_eq_one_right _ this

#print axioms short_isUnit
end FiniteLaw
