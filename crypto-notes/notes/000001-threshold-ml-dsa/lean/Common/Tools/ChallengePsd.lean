import Common.HintMlwe.Statement
import Common.Tools.ChallengeSet

/-! # A bound on the spectrum of the challenges makes B I - CᵀC positive semidefinite

`C` stacks the products by `N` challenges. Evaluation at the 256 roots of `X^256 + 1` turns each product into a product of
values, and Parseval's identity gives the squared norm. -/

noncomputable section
open Finset Matrix Complex

namespace Common.Challenge

/-- ω = exp(πi/256), a primitive 512th root of unity. -/
def om : ℂ := Complex.exp (Real.pi * I / 256)
/-- The root ζ_j = ω^(2j+1) of X^256 + 1. -/
def zeta (j : Fin 256) : ℂ := om ^ (2 * (j : ℕ) + 1)
/-- The values of a real polynomial at the 256 roots. -/
def ev (v : Fin 256 → ℝ) (j : Fin 256) : ℂ := ∑ k : Fin 256, (v k : ℂ) * zeta j ^ (k : ℕ)
/-- The negacyclic product c v. -/
def conv (c : Fin 256 → ℤ) (v : Fin 256 → ℝ) (a : Fin 256) : ℝ :=
  ∑ e : Fin 256, (if e ≤ a then (c (a - e) : ℝ) else -(c (a - e) : ℝ)) * v e

theorem om_pow_256 : om ^ 256 = -1 := by
  rw [om, ← Complex.exp_nat_mul]
  have : ((256 : ℕ) : ℂ) * (Real.pi * I / 256) = Real.pi * I := by push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

theorem om_pow_512 : om ^ 512 = 1 := by
  rw [show 512 = 256 * 2 by rfl, pow_mul, om_pow_256]; norm_num

theorem om_sq_prim : IsPrimitiveRoot (om ^ 2) 256 := by
  have h := Complex.isPrimitiveRoot_exp 256 (by norm_num)
  have e : om ^ 2 = Complex.exp (2 * Real.pi * I / (256 : ℕ)) := by
    rw [om, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [e]; exact h

theorem zeta_pow_256 (j : Fin 256) : zeta j ^ 256 = -1 := by
  rw [zeta, ← pow_mul, mul_comm, pow_mul, om_pow_256, Odd.neg_one_pow ⟨j, rfl⟩]

theorem norm_om : ‖om‖ = 1 := by
  rw [om, Complex.norm_exp]
  simp [Complex.mul_re]

theorem conj_om : (starRingEnd ℂ) om = om ^ 511 := by
  have h1 : (starRingEnd ℂ) om * om = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_om]; norm_num
  have h2 : om ^ 511 * om = 1 := by rw [← pow_succ, om_pow_512]
  exact mul_right_cancel₀ (by intro h; rw [h] at h2; simp at h2) (h1.trans h2.symm)

/-- The orthogonality of the 256 roots. -/
theorem sum_zeta (k l : Fin 256) :
    ∑ j : Fin 256, zeta j ^ (k : ℕ) * (starRingEnd ℂ) (zeta j) ^ (l : ℕ) = if k = l then 256 else 0 := by
  have hterm : ∀ j : Fin 256, zeta j ^ (k : ℕ) * (starRingEnd ℂ) (zeta j) ^ (l : ℕ) =
      om ^ ((k : ℕ) + 511 * l) * ((om ^ 2) ^ ((k : ℕ) + 511 * l)) ^ (j : ℕ) := by
    intro j
    rw [zeta, map_pow, conj_om]
    simp only [← pow_mul, ← pow_add]
    congr 1; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j => ((om ^ 2) ^ ((k : ℕ) + 511 * l)) ^ j) 256]
  split_ifs with hkl
  · subst hkl
    have h1 : (om ^ 2) ^ ((k : ℕ) + 511 * k) = 1 := by
      rw [← pow_mul, show 2 * ((k : ℕ) + 511 * k) = 512 * (2 * k) by ring, pow_mul, om_pow_512, one_pow]
    have h2 : om ^ ((k : ℕ) + 511 * k) = 1 := by
      rw [show (k : ℕ) + 511 * k = 512 * k by ring, pow_mul, om_pow_512, one_pow]
    simp [h1, h2]
  · have hx : (om ^ 2) ^ ((k : ℕ) + 511 * l) ≠ 1 := by
      rw [Ne, om_sq_prim.pow_eq_one_iff_dvd]
      intro hd; apply hkl; ext; have := k.isLt; have := l.isLt; omega
    rw [geom_sum_eq hx, ← pow_mul, mul_comm ((k : ℕ) + 511 * l), pow_mul, om_sq_prim.pow_eq_one, one_pow, sub_self,
      zero_div, mul_zero]

theorem parseval (v : Fin 256 → ℝ) : ∑ j, ‖ev v j‖ ^ 2 = 256 * ∑ k, v k ^ 2 := by
  have hc : ∀ j, ((‖ev v j‖ ^ 2 : ℝ) : ℂ) = ∑ k, ∑ l, ((v k * v l : ℝ) : ℂ) *
      (zeta j ^ (k : ℕ) * (starRingEnd ℂ) (zeta j) ^ (l : ℕ)) := by
    intro j
    push_cast
    rw [← Complex.mul_conj', ev, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, Complex.conj_ofReal, map_pow]; ring
  have h : ((∑ j, ‖ev v j‖ ^ 2 : ℝ) : ℂ) = ((256 * ∑ k, v k ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [hc]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (γ := Fin 256) (s := Finset.univ) (t := Finset.univ)
      (f := fun j l => ((v _ * v l : ℝ) : ℂ) * _)]
    simp_rw [← Finset.mul_sum, sum_zeta]
    simp [Finset.mul_sum, pow_two, mul_comm]
  exact_mod_cast h

theorem sum_shift (c : Fin 256 → ℤ) (j e : Fin 256) :
    ∑ a : Fin 256, (((if e ≤ a then (c (a - e) : ℝ) else -(c (a - e) : ℝ)) : ℝ) : ℂ) * zeta j ^ (a : ℕ) =
      zeta j ^ (e : ℕ) * evalAt c (zeta j) := by
  rw [← Equiv.sum_comp (Equiv.addRight e)]
  simp only [Equiv.coe_addRight, add_sub_cancel_right, evalAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hv : ((t + e : Fin 256) : ℕ) = ((t : ℕ) + e) % 256 := Fin.val_add t e
  have ht := t.isLt; have he := e.isLt
  by_cases h : (t : ℕ) + e < 256
  · have hle : e ≤ t + e := by rw [Fin.le_def, hv, Nat.mod_eq_of_lt h]; omega
    rw [if_pos hle, hv, Nat.mod_eq_of_lt h, pow_add]; push_cast; ring
  · have hle : ¬ e ≤ t + e := by rw [Fin.le_def, hv]; omega
    have hw : ((t : ℕ) + e) % 256 + 256 = (t : ℕ) + e := by omega
    have hz : zeta j ^ ((t : ℕ) + e) = - zeta j ^ (((t : ℕ) + e) % 256) := by
      conv_lhs => rw [← hw]
      rw [pow_add, zeta_pow_256]; ring
    rw [if_neg hle, hv, show zeta j ^ (e : ℕ) * ((c t : ℂ) * zeta j ^ (t : ℕ)) =
      (c t : ℂ) * zeta j ^ ((t : ℕ) + e) by rw [pow_add]; ring, hz]
    push_cast; ring

theorem ev_conv (c : Fin 256 → ℤ) (v : Fin 256 → ℝ) (j : Fin 256) :
    ev (conv c v) j = evalAt c (zeta j) * ev v j := by
  simp only [ev, conv]
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ e : Fin 256, ∑ a : Fin 256, (((if e ≤ a then (c (a - e) : ℝ) else -(c (a - e) : ℝ)) : ℝ) : ℂ) *
      (v e : ℂ) * zeta j ^ (a : ℕ) = (v e : ℂ) * (zeta j ^ (e : ℕ) * evalAt c (zeta j)) := by
    intro e
    rw [← sum_shift c j e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [Finset.sum_congr rfl fun e _ => by exact_mod_cast this e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => by ring

theorem stack_mulVec {N n : ℕ} (o : Fin N → Out) (v : Fin (n * 256) → ℝ) (p : Fin N × Fin (n * 256)) :
    (stack n o *ᵥ v) p = scale (Common.sampleInBall (o p.1)) v p.2 := by
  simp only [mulVec, dotProduct, stack, Matrix.of_apply, scale, ringMul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

theorem scale_emb (c : Fin 256 → ℤ) (x : Fin (1 * 256) → ℝ) (e : Fin 256) :
    scale c x (finProdFinEquiv ((0 : Fin 1), e)) = conv c (fun e' => x (finProdFinEquiv ((0 : Fin 1), e'))) e := by
  have h := finProdFinEquiv.symm_apply_apply ((0 : Fin 1), e)
  rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at h
  simp only [scale, ringMul, conv, h.1, h.2]

theorem psd_of_spec {N : ℕ} (o : Fin N → Out) (B : ℝ)
    (h : ∀ ζ : ℂ, ζ ^ 256 = -1 → ∑ i, Common.Challenge.spec (Common.sampleInBall (o i)) ζ ≤ B) :
    (B • 1 - (stack 1 o).transpose * stack 1 o).PosSemidef := by
  set M := stack 1 o
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, eq_comm, mul_comm]
  · have hq : star x ⬝ᵥ ((B • 1 - Mᵀ * M) *ᵥ x) = B * (x ⬝ᵥ x) - (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
      rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, dotProduct_sub, dotProduct_smul,
        dotProduct_mulVec, vecMul_transpose, smul_eq_mul]
    rw [hq, sub_nonneg]
    set x' : Fin 256 → ℝ := fun e => x (finProdFinEquiv ((0 : Fin 1), e)) with hx'
    have hx : x ⬝ᵥ x = ∑ e, x' e ^ 2 := by
      simp only [dotProduct]
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_one]
      simp [x', pow_two]
    have hMx : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = ∑ i, ∑ e, conv (Common.sampleInBall (o i)) x' e ^ 2 := by
      simp only [dotProduct]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_one]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [stack_mulVec, pow_two, scale_emb]
    have hconv : ∀ c : Fin 256 → ℤ, ∑ e, conv c x' e ^ 2 = (1 / 256) * ∑ j, spec c (zeta j) * ‖ev x' j‖ ^ 2 := by
      intro c
      have := parseval (conv c x')
      simp_rw [ev_conv, norm_mul, mul_pow] at this
      simp only [spec]
      rw [this]; ring
    rw [hx, hMx]
    simp_rw [hconv]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    have hp := parseval x'
    calc (1 / 256) * ∑ j, (∑ i, spec (Common.sampleInBall (o i)) (zeta j)) * ‖ev x' j‖ ^ 2
        ≤ (1 / 256) * ∑ j, B * ‖ev x' j‖ ^ 2 := by
          gcongr with j
          exact h _ (zeta_pow_256 j)
      _ = B * ∑ e, x' e ^ 2 := by rw [← Finset.mul_sum, hp]; ring

end Common.Challenge
