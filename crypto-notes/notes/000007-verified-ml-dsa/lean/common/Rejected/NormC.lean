import Rejected.NormA
open Finset Polynomial
namespace Rejected.Norm
noncomputable section

theorem two_eq_zero : ((2 : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 2).2 dvd_rfl
theorem one_eq_neg : (1 : ZMod 2) = -1 := by decide

theorem even_at_one (e : ℕ) (x : ℂ) (hx : x ^ 2 ^ e = -1) (f : ℤ[X]) (h : aeval x f = 0) : (2 : ℤ) ∣ eval 1 f := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨N, hN⟩ := univ_norm e f
  have hpos : 0 < 2 ^ e := Nat.two_pow_pos e
  have h1 : (N : ℂ) = 0 := by
    rw [← hN ℂ x hx]
    exact prod_eq_zero (mem_range.2 hpos) (by rw [mul_zero, zero_add, pow_one, h])
  have h2 : N = 0 := by exact_mod_cast h1
  have h3 := hN (ZMod 2) 1 (by rw [one_pow]; exact one_eq_neg)
  rw [h2, Int.cast_zero, prod_eq_zero_iff] at h3
  obtain ⟨s, _, hs⟩ := h3
  rw [one_pow, ← Int.cast_one, aeval_cast] at hs
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hs

theorem frob (e : ℕ) : ∃ k : ℤ[X], X ^ 2 ^ e + 1 = (X - 1) ^ 2 ^ e + 2 * k := by
  induction e with
  | zero => exact ⟨1, by rw [pow_zero, pow_one, pow_one]; ring⟩
  | succ e ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨2 * (X - 1) ^ 2 ^ e * k + 2 * k ^ 2 - X ^ 2 ^ e, ?_⟩
    rw [pow_succ, pow_mul, pow_mul]
    generalize (X : ℤ[X]) ^ 2 ^ e = a at hk ⊢
    generalize ((X : ℤ[X]) - 1) ^ 2 ^ e = b at hk ⊢
    linear_combination (a + 1 + b + 2 * k) * hk

theorem descent (e : ℕ) (x : ℂ) (hx : x ^ 2 ^ e = -1) (j : ℕ) (hj : j ≤ 2 ^ e) (f : ℤ[X]) (h : aeval x f = 0) :
    ∃ g r : ℤ[X], f = (X - 1) ^ j * g + 2 * r := by
  induction j generalizing f with
  | zero => exact ⟨f, 0, by ring⟩
  | succ j ih =>
    obtain ⟨c, hc⟩ := even_at_one e x hx f h
    have hroot : IsRoot (f - C c * (X ^ 2 ^ e + 1)) 1 := by
      rw [IsRoot, eval_sub, eval_mul, eval_C, eval_add, eval_pow, eval_X, eval_one, one_pow, hc]; ring
    obtain ⟨f1, hf1⟩ := dvd_iff_isRoot.2 hroot
    have hx1 : x - 1 ≠ 0 := by
      intro h0
      rw [sub_eq_zero.1 h0, one_pow] at hx
      have h2 : (1 : ℝ) = -1 := congrArg Complex.re hx
      linarith
    have h1 : aeval x f1 = 0 := by
      have := congrArg (aeval x) hf1
      rw [map_sub, map_mul, map_mul, map_add, map_pow, map_sub, aeval_X, map_one, hx, h, neg_add_cancel, mul_zero,
        sub_zero, C_1, map_one] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hx1
    obtain ⟨g, r, hg⟩ := ih (by omega) f1 h1
    obtain ⟨k, hk⟩ := frob e
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj
    refine ⟨g + C c * (X - 1) ^ m, (X - 1) * r + C c * k, ?_⟩
    rw [hk, C_1, hg] at hf1
    rw [hm, pow_add] at hf1
    rw [pow_succ] at hf1 ⊢
    linear_combination hf1

theorem even_coeff (e : ℕ) (x : ℂ) (hx : x ^ 2 ^ e = -1) (U : ℕ → ℤ) (h : aeval x (pol (2 ^ e) U) = 0) :
    ∀ t < 2 ^ e, (2 : ℤ) ∣ U t := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, r, hg⟩ := descent e x hx (2 ^ e) le_rfl _ h
  obtain ⟨k, hk⟩ := frob e
  have h1 : pol (2 ^ e) U = (X ^ 2 ^ e + C 1) * g + C 2 * (r - k * g) := by
    have h2 : (C 2 : ℤ[X]) = 2 := rfl
    rw [C_1, h2, hg, hk]; ring
  have h2 : (pol (2 ^ e) U).map (Int.castRingHom (ZMod 2))
      = (X ^ 2 ^ e + C 1) * g.map (Int.castRingHom (ZMod 2)) := by
    have h0 : (Int.castRingHom (ZMod 2)) 2 = 0 := by rw [eq_intCast]; exact two_eq_zero
    rw [h1, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
      map_X, map_C, map_C, h0, map_one, C_0, zero_mul, add_zero]
  have h3 : (pol (2 ^ e) U).map (Int.castRingHom (ZMod 2)) = 0 := by
    apply eq_zero_of_dvd_of_degree_lt ⟨_, h2⟩
    rw [degree_X_pow_add_C (Nat.two_pow_pos e), degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_map, coeff_pol, if_neg (by omega), map_zero]
  intro t ht
  have h4 := congrArg (fun p => coeff p t) h3
  simp only [coeff_map, coeff_pol, if_pos ht, coeff_zero, eq_intCast] at h4
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h4

/-- 1, x, ..., x^(n-1) are independent over Z when x^n = -1, n = 2^e. -/
theorem indep (e : ℕ) (x : ℂ) (hx : x ^ 2 ^ e = -1) (B : ℕ) (U : ℕ → ℤ) (hB : ∀ t < 2 ^ e, |U t| ≤ B)
    (h : aeval x (pol (2 ^ e) U) = 0) : ∀ t < 2 ^ e, U t = 0 := by
  induction B generalizing U with
  | zero => intro t ht; have := abs_le.1 (hB t ht); omega
  | succ B ih =>
    have hev := even_coeff e x hx U h
    have h1 := ih (fun t => U t / 2) (fun t ht => by
      have := abs_le.1 (hB t ht)
      have := hev t ht
      rw [abs_le]; push_cast at *; constructor <;> omega) (by
      rw [aeval_pol] at h ⊢
      have h2 : ∑ t ∈ range (2 ^ e), (U t : ℂ) * x ^ t = 2 * ∑ t ∈ range (2 ^ e), ((U t / 2 : ℤ) : ℂ) * x ^ t := by
        rw [mul_sum]
        refine sum_congr rfl fun t ht => ?_
        have h3 : U t = 2 * (U t / 2) := by have := hev t (mem_range.1 ht); omega
        rw [← mul_assoc]; congr 1
        rw [h3]; push_cast; rw [← h3]
      rw [h2] at h
      exact (mul_eq_zero.1 h).resolve_left two_ne_zero)
    intro t ht
    have := h1 t ht
    have := hev t ht
    omega

end
end Rejected.Norm
