import Seed.Proof.Keys.Law
/-! # The product with a short element has a large image mod 3329

The first part holds lemmas that read no modulus. Let a be a nonzero element of ℤ[X]/(X^256 + 1)
with coefficients in [-4, 4]. The cokernel of the product with a mod p is a quotient of the cokernel over ℤ, whose size
is the determinant, at most 2^1536. The kernel mod p has an even dimension, since no element of F_p has order 512. So
the kernel has dimension 130 at most, or 65 slots. -/
noncomputable section
namespace Seed.Keys
open Finset Matrix

/-- The matrix of the product with a. -/
def times {R : Type} [Ring R] (a : Fin 256 → R) : Matrix (Fin 256) (Fin 256) R :=
  fun k e => if e ≤ k then a (k - e) else -a (k - e)

theorem row_times {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {x : S} (hx : x ^ 256 = -1) (a : Fin 256 → R)
    (e : Fin 256) : ∑ k : Fin 256, x ^ (k : ℕ) * φ (times a k e) = (∑ m : Fin 256, φ (a m) * x ^ (m : ℕ)) * x ^ (e : ℕ) := by
  rw [sum_mul, ← Equiv.sum_comp (Equiv.addRight e)]
  refine sum_congr rfl fun m _ => ?_
  have hm := m.isLt
  have he := e.isLt
  simp only [Equiv.coe_addRight, times, add_sub_cancel_right]
  rw [mul_assoc, ← pow_add]
  by_cases h : (m : ℕ) + e < 256
  · have h1 : ((m + e : Fin 256) : ℕ) = m + e := by rw [Fin.val_add]; omega
    rw [if_pos (by rw [Fin.le_def]; omega), h1, mul_comm]
  · have h1 : ((m + e : Fin 256) : ℕ) + 256 = m + e := by rw [Fin.val_add]; omega
    rw [if_neg (by rw [Fin.le_def]; omega), ← h1, pow_add, hx, map_neg]
    ring

theorem free_powers : ∃ ω : ℂ, ω ^ 256 = -1 ∧ ∀ x : Fin 256 → ℤ, ∑ k, (x k : ℂ) * ω ^ (k : ℕ) = 0 → x = 0 := by
  have hp := Complex.isPrimitiveRoot_exp 512 (by norm_num)
  refine ⟨_, (hp.pow (by norm_num) (show 512 = 256 * 2 from rfl)).eq_neg_one_of_two_right, fun x hx => ?_⟩
  have hd : (minpoly ℚ (Complex.exp (2 * Real.pi * Complex.I / (512 : ℕ)))).natDegree = 256 := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hp (by norm_num), Polynomial.natDegree_cyclotomic,
      show 512 = 2 ^ (8 + 1) from rfl, Nat.totient_prime_pow_succ Nat.prime_two]
    rfl
  have hl := linearIndependent_pow (K := ℚ) (Complex.exp (2 * Real.pi * Complex.I / (512 : ℕ)))
  rw [hd] at hl
  funext k
  have := Fintype.linearIndependent_iff.1 hl (fun k => (x k : ℚ)) (by simpa [Rat.smul_def] using hx) k
  exact_mod_cast this

theorem det_ne_zero {a : Fin 256 → ℤ} (ha : a ≠ 0) : (times a).det ≠ 0 := fun h => by
  obtain ⟨v, hv, h0⟩ := exists_mulVec_eq_zero_iff.2 h
  obtain ⟨ω, hω, hf⟩ := free_powers
  have h1 : (∑ m : Fin 256, (a m : ℂ) * ω ^ (m : ℕ)) * ∑ e : Fin 256, (v e : ℂ) * ω ^ (e : ℕ) = 0 := by
    have h2 : ∑ k : Fin 256, ω ^ (k : ℕ) * ((times a *ᵥ v) k : ℂ) = 0 := by simp [h0]
    rw [← h2, mul_sum]
    simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    have h3 := row_times (Int.castRingHom ℂ) hω a e
    simp only [eq_intCast] at h3
    rw [mul_comm (v e : ℂ), ← mul_assoc, ← h3, sum_mul]
    exact sum_congr rfl fun k _ => mul_assoc ..
  exact (mul_eq_zero.1 h1).elim (fun h => ha (hf a h)) fun h => hv (hf v h)

theorem det_sq_le (a : Fin 256 → ℤ) : (times a).det ^ 2 ≤ (∑ k, a k ^ 2) ^ 256 := by
  let R : Matrix (Fin 256) (Fin 256) ℝ := (times a).map (↑)
  have hP := posSemidef_conjTranspose_mul_self R
  have hdet : (((times a).det : ℤ) : ℝ) ^ 2 = ∏ i, hP.1.eigenvalues i := by
    have := hP.1.det_eq_prod_eigenvalues
    rw [det_mul, det_conjTranspose, star_trivial] at this
    rw [show (((times a).det : ℤ) : ℝ) = R.det from (Int.castRingHom ℝ).map_det _, sq, this]
    simp
  have htr : ∑ i, hP.1.eigenvalues i = 256 * ((∑ k, a k ^ 2 : ℤ) : ℝ) := by
    have := hP.1.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at this
    rw [← this]
    have hc : ∀ e, (Rᴴ * R) e e = ((∑ k, a k ^ 2 : ℤ) : ℝ) := fun e => by
      rw [mul_apply, Int.cast_sum, ← Equiv.sum_comp (Equiv.addRight e)]
      refine sum_congr rfl fun k _ => ?_
      simp only [conjTranspose_apply, star_trivial, R, map_apply, times, Equiv.coe_addRight, add_sub_cancel_right]
      split <;> push_cast <;> ring
    simp only [trace, diag_apply, hc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have h0 := hP.eigenvalues_nonneg
  have hm := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin 256 => ((256 : ℕ) : ℝ)⁻¹) hP.1.eigenvalues
    (fun _ _ => by positivity) (by simp) fun i _ => h0 i
  rw [Real.finsetProd_rpow _ _ (fun i _ => h0 i), ← mul_sum, htr, ← hdet] at hm
  have h2 := pow_le_pow_left₀ (by positivity) hm 256
  rw [Real.rpow_inv_natCast_pow (by positivity) (by norm_num), ← mul_assoc,
    show ((256 : ℕ) : ℝ)⁻¹ * 256 = 1 by norm_num, one_mul] at h2
  exact_mod_cast h2

/-- The cokernel of an integer matrix mod 3329 is no larger than its determinant. -/
theorem coker_le {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ) (h : M.det ≠ 0) :
    Nat.card ((n → Zp) ⧸ LinearMap.range (toLin' (M.map (Int.castRingHom Zp)))) ≤ M.det.natAbs := by
  have hi : Function.Injective (toLin' M) := fun x y e => by
    by_contra hne
    exact h (exists_mulVec_eq_zero_iff.1 ⟨x - y, sub_ne_zero.2 hne, by
      rw [mulVec_sub]; exact sub_eq_zero.2 e⟩)
  have hc := Submodule.natAbs_det_equiv (LinearMap.range (toLin' M)) (LinearEquiv.ofInjective _ hi)
  have he : (LinearMap.range (toLin' M)).subtype ∘ₗ
      AddMonoidHom.toIntLinearMap (LinearEquiv.ofInjective _ hi : (n → ℤ) →+ LinearMap.range (toLin' M)) = toLin' M :=
    LinearMap.ext fun _ => rfl
  rw [he, LinearMap.det_toLin'] at hc
  let W := LinearMap.range (toLin' (M.map (Int.castRingHom Zp)))
  let red : (n → ℤ) →+ (n → Zp) := AddMonoidHom.compLeft (Int.castAddHom Zp) n
  let π : ((n → ℤ) ⧸ (LinearMap.range (toLin' M)).toAddSubgroup) →+ ((n → Zp) ⧸ W.toAddSubgroup) :=
    QuotientAddGroup.map _ _ red (by
      rintro _ ⟨x, rfl⟩
      refine ⟨red x, funext fun i => ?_⟩
      simp [red, mulVec, dotProduct])
  have hs : Function.Surjective π := fun y => by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine ⟨QuotientAddGroup.mk fun i => ((y i).val : ℤ), congrArg QuotientAddGroup.mk (funext fun i => ?_)⟩
    simp [red]
  have hf : Finite ((n → ℤ) ⧸ (LinearMap.range (toLin' M)).toAddSubgroup) :=
    Nat.finite_of_card_ne_zero (by
      have : Nat.card ((n → ℤ) ⧸ LinearMap.range (toLin' M)) ≠ 0 := hc ▸ Int.natAbs_ne_zero.2 h
      exact this)
  rw [hc]
  exact @Nat.card_le_card_of_surjective _ _ hf π hs

/-- A subspace over F_3329 that a map T with T^256 = -1 keeps has an even dimension. -/
theorem even_finrank {U : Type} [AddCommGroup U] [Module Zp U] [FiniteDimensional Zp U] (T : U →ₗ[Zp] U)
    (hT : T ^ 256 = -1) : Even (Module.finrank Zp U) := by
  by_contra ho
  have h1 : LinearMap.det T ^ 256 = -1 := by
    rw [← map_pow, hT, ← neg_one_smul Zp (1 : U →ₗ[Zp] U), LinearMap.det_smul, map_one, mul_one,
      (Nat.not_even_iff_odd.1 ho).neg_one_pow]
  have h0 : LinearMap.det T ≠ 0 := fun e => by
    rw [e, zero_pow (by norm_num)] at h1
    exact absurd h1 (by decide)
  have h2 := ZMod.pow_card_sub_one_eq_one h0
  rw [show 3329 - 1 = 256 * 13 from rfl, pow_mul, h1] at h2
  exact absurd h2 (by decide)
end Seed.Keys
