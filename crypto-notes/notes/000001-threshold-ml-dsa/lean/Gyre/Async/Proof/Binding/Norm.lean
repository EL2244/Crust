import Common.Regularity.Proof.Ring
open Common Common.Regularity.Ring
noncomputable section
namespace Gyre.Async.Base.Bind
open Finset Matrix

def times (a : Fin 256 → ℤ) : Matrix (Fin 256) (Fin 256) ℤ := fun k e => if e ≤ k then a (k - e) else -a (k - e)

theorem row_times {S : Type} [CommRing S] {x : S} (hx : x ^ 256 = -1) (a : Fin 256 → ℤ) (e : Fin 256) :
    ∑ k : Fin 256, x ^ (k : ℕ) * (times a k e : S) = (∑ m : Fin 256, (a m : S) * x ^ (m : ℕ)) * x ^ (e : ℕ) := by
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
    rw [if_neg (by rw [Fin.le_def]; omega), ← h1, pow_add, hx]
    push_cast
    ring

theorem pow_dvd_det (a : Fin 256 → ℤ) (S : Finset (Fin 256)) (hS : ∀ i ∈ S, ev (rt i) (fun k => (a k : Fq)) = 0) :
    (q : ℤ) ^ S.card ∣ (times a).det := by
  let V : Matrix (Fin 256) (Fin 256) ℤ := vandermonde fun i => ((rt i).val : ℤ)
  have hq : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 primeQ.out
  have hV : ¬ (q : ℤ) ∣ V.det := fun h => by
    have h0 : ((V.det : ℤ) : Fq) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 h
    have h1 : ((V.det : ℤ) : Fq) = (vandermonde rt).det := by
      rw [show ((V.det : ℤ) : Fq) = (Int.castRingHom Fq) V.det from rfl, RingHom.map_det]
      refine congrArg det (Matrix.ext fun i k => ?_)
      simp [V, vandermonde_apply]
    exact det_vandermonde_ne_zero_iff.2 rt_injective (h1 ▸ h0)
  refine hq.pow_dvd_of_dvd_mul_left _ hV ?_
  have hd : ∀ i ∈ S, ∀ e, (q : ℤ) ∣ (V * times a) i e := fun i hi e => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := row_times (rt_pow i) a e
    rw [show (∑ m : Fin 256, (a m : Fq) * rt i ^ (m : ℕ)) = 0 from hS i hi, zero_mul] at this
    rw [← this, mul_apply]
    push_cast
    simp [V, vandermonde_apply]
  let c : Fin 256 → ℤ := fun i => if i ∈ S then q else 1
  have hm : V * times a = diagonal c * of fun i e => (V * times a) i e / c i := by
    ext i e
    rw [diagonal_mul, of_apply]
    by_cases hi : i ∈ S
    · simp only [c, if_pos hi]
      exact (Int.mul_ediv_cancel' (hd i hi e)).symm
    · simp only [c, if_neg hi, one_mul, Int.ediv_one]
  rw [← det_mul, hm, det_mul, det_diagonal]
  refine Dvd.dvd.mul_right (dvd_of_eq ?_) _
  simp [c, prod_ite_mem]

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
    rw [mul_comm (v e : ℂ), ← mul_assoc, ← row_times hω, sum_mul]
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

theorem pow_le_of_vanish {a : Fin 256 → ℤ} (ha : a ≠ 0) {S : Finset (Fin 256)}
    (hS : ∀ i ∈ S, ev (rt i) (fun k => (a k : Fq)) = 0) {w : ℕ} (hw : ∑ k, a k ^ 2 ≤ w) : q ^ S.card ≤ w ^ 128 := by
  have h1 : (q : ℤ) ^ S.card ≤ |(times a).det| :=
    Int.le_of_dvd (abs_pos.2 (det_ne_zero ha)) ((dvd_abs _ _).2 (pow_dvd_det a S hS))
  have h2 : |(times a).det| ^ 2 ≤ ((w : ℤ) ^ 128) ^ 2 := by
    rw [sq_abs, ← pow_mul, show 128 * 2 = 256 from rfl]
    have h0 : 0 ≤ ∑ k, a k ^ 2 := sum_nonneg fun k _ => sq_nonneg (a k)
    have h3 := det_sq_le a
    generalize ∑ k, a k ^ 2 = x at h0 h3 hw
    exact h3.trans (pow_le_pow_left₀ h0 hw 256)
  exact_mod_cast h1.trans (le_of_sq_le_sq h2 (pow_nonneg (Int.natCast_nonneg w) 128))
end Gyre.Async.Base.Bind
