import Ml87.Glaze.Common.Smoothing.Proof.Defs
-- A copy of `Common.Smoothing.Proof.Character`, cut to what is used here, with no constant changed.
/-! # Poisson summation with a character of ℤ_q -/
namespace Common.Smoothing
open Real Finset Matrix

theorem one_Qr_pos : (0 : ℝ) < (q : ℝ) := by norm_num [q]

theorem dualVar_pos {v : ℝ} (hv : 0 < v) : 0 < dualVar v := by
  unfold dualVar
  have := one_Qr_pos
  have := Real.pi_pos
  positivity

theorem dualVar_dualVar {v : ℝ} (hv : 0 < v) : dualVar (dualVar v) = v := by
  unfold dualVar
  have h1 := one_Qr_pos.ne'
  have h2 := Real.pi_pos.ne'
  have h3 := hv.ne'
  field_simp

theorem dualVar_anti {v v' : ℝ} (hv : 0 < v) (h : v ≤ v') : dualVar v' ≤ dualVar v := by
  unfold dualVar
  have := Real.pi_pos
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have : 0 ≤ 4 * π ^ 2 := by positivity
  exact mul_le_mul_of_nonneg_left h this

theorem summable_th {u : ℝ} (hu : 0 < u) (t : Fq) :
    Summable fun k : ℤ => exp (-((q : ℝ) * k + (t.val : ℝ)) ^ 2 / (2 * u)) := by
  have hQ := one_Qr_pos
  have h := summable_theta (u := u / (q : ℝ) ^ 2) (by positivity)
    (-(t.val : ℝ) / q)
  refine h.congr fun k => ?_
  congr 1
  have h1 := hQ.ne'
  have h2 := hu.ne'
  field_simp
  ring

theorem th_nonneg (u : ℝ) (t : Fq) : 0 ≤ th u t :=
  tsum_nonneg fun _ => (exp_pos _).le

theorem th_mono {u u' : ℝ} (hu : 0 < u) (h : u ≤ u') (t : Fq) : th u t ≤ th u' t := by
  refine (summable_th hu t).tsum_le_tsum (fun k => ?_) (summable_th (hu.trans_le h) t)
  apply Real.exp_le_exp.2
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

theorem th_zero {u : ℝ} (hu : 0 < u) : th u 0 = 1 + eps (dualVar u) := by
  have hv := dualVar_pos hu
  have h1 : th u 0 = ∑' k : ℤ, Real.exp (-(2 * π ^ 2 * dualVar u * (k : ℝ) ^ 2)) := by
    unfold th
    refine tsum_congr fun k => ?_
    congr 1
    rw [ZMod.val_zero]
    unfold dualVar
    have h2 := Real.pi_pos.ne'
    have h3 := hu.ne'
    push_cast
    field_simp
    ring
  rw [h1, (summable_dual hv).tsum_eq_add_tsum_ite 0]
  simp [eps]

theorem one_le_th_zero {u : ℝ} (hu : 0 < u) : 1 ≤ th u 0 := by
  rw [th_zero hu]
  have := eps_nonneg (dualVar u)
  linarith

theorem one_N_nonneg (v x : ℝ) : 0 ≤ N v x := div_nonneg (exp_pos _).le (Real.sqrt_nonneg _)

theorem summable_N {v : ℝ} (hv : 0 < v) (μ : ℝ) : Summable fun n : ℤ => N v ((n : ℝ) - μ) :=
  (summable_theta hv μ).div_const _

/-- Poisson summation for a shifted, modulated Gaussian. -/
theorem one_poisson {v : ℝ} (hv : 0 < v) (μ τ : ℝ) :
    ∑' n : ℤ, (N v ((n : ℝ) - μ) : ℂ) * Complex.exp (2 * π * Complex.I * (τ * n)) =
      ∑' k : ℤ, (Real.exp (-(2 * π ^ 2 * v * ((k : ℝ) - τ) ^ 2)) : ℂ) *
        Complex.exp (((-(2 * π * μ * ((k : ℝ) - τ)) : ℝ) : ℂ) * Complex.I) := by
  have hpos : 0 < 2 * π * v := by have := Real.pi_pos; positivity
  have hapos : 0 < (2 * π * v)⁻¹ := inv_pos.2 hpos
  have h := Complex.tsum_exp_neg_quadratic (a := (((2 * π * v)⁻¹ : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; exact hapos) ((((2 * π * v)⁻¹ * μ : ℝ) : ℂ) + Complex.I * τ)
  have hsq : (((2 * π * v)⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (((√(2 * π * v))⁻¹ : ℝ) : ℂ) := by
    rw [← Real.sqrt_inv, Real.sqrt_eq_rpow, Complex.ofReal_cpow hapos.le]
    norm_num
  have hs : 0 < √(2 * π * v) := Real.sqrt_pos.2 hpos
  have hne : ((√(2 * π * v) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  set c0 : ℂ := Complex.exp (-(μ : ℂ) ^ 2 / (2 * v)) with hc0
  have hL : ∀ n : ℤ, (N v ((n : ℝ) - μ) : ℂ) * Complex.exp (2 * π * Complex.I * (τ * n)) =
      (c0 / (√(2 * π * v) : ℝ)) * Complex.exp (-π * (((2 * π * v)⁻¹ : ℝ) : ℂ) * n ^ 2 +
        2 * π * ((((2 * π * v)⁻¹ * μ : ℝ) : ℂ) + Complex.I * τ) * n) := by
    intro n
    unfold N
    rw [Complex.ofReal_div, Complex.ofReal_exp, hc0, div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring
  have hR : ∀ k : ℤ, (Real.exp (-(2 * π ^ 2 * v * ((k : ℝ) - τ) ^ 2)) : ℂ) *
        Complex.exp (((-(2 * π * μ * ((k : ℝ) - τ)) : ℝ) : ℂ) * Complex.I) =
      c0 * Complex.exp (-π / (((2 * π * v)⁻¹ : ℝ) : ℂ) *
        (k + Complex.I * ((((2 * π * v)⁻¹ * μ : ℝ) : ℂ) + Complex.I * τ)) ^ 2) := by
    intro k
    rw [Complex.ofReal_exp, hc0, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hI : Complex.I * ((((2 * π * v)⁻¹ * μ : ℝ) : ℂ) + Complex.I * τ) =
        Complex.I * (((2 * π * v)⁻¹ * μ : ℝ) : ℂ) - τ := by
      rw [mul_add, ← mul_assoc Complex.I Complex.I, Complex.I_mul_I]; ring
    rw [hI]
    have hI2 : ((k : ℂ) + (Complex.I * (((2 * π * v)⁻¹ * μ : ℝ) : ℂ) - τ)) ^ 2 =
        ((k : ℂ) - τ) ^ 2 + 2 * Complex.I * (((2 * π * v)⁻¹ * μ : ℝ) : ℂ) * (k - τ) -
          (((2 * π * v)⁻¹ * μ : ℝ) : ℂ) ^ 2 := by
      have := Complex.I_sq
      linear_combination ((((2 * π * v)⁻¹ * μ : ℝ) : ℂ) ^ 2) * this
    rw [hI2]
    push_cast
    field_simp
    ring
  simp_rw [hL, hR]
  rw [tsum_mul_left, tsum_mul_left, h, hsq]
  push_cast
  field_simp

theorem one_psi_eq (t : Fq) (n : ℤ) :
    ψ (t * (n : Fq)) = Complex.exp (2 * π * Complex.I * ((((t.val : ℝ) / q : ℝ) : ℂ) * n)) := by
  have h : t * (n : Fq) = (((t.val : ℤ) * n : ℤ) : Fq) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [h, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

theorem th_dual {v : ℝ} (hv : 0 < v) (t : Fq) :
    th (dualVar v) t = ∑' k : ℤ, Real.exp (-(2 * π ^ 2 * v * ((k : ℝ) - (t.val : ℝ) / q) ^ 2)) := by
  unfold th
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k => ?_
  congr 1
  unfold dualVar
  have h1 := one_Qr_pos.ne'
  have h2 := Real.pi_pos.ne'
  have h3 := hv.ne'
  simp only [Equiv.neg_apply]
  push_cast
  field_simp
  ring

theorem summable_th_dual {v : ℝ} (hv : 0 < v) (τ : ℝ) :
    Summable fun k : ℤ => Real.exp (-(2 * π ^ 2 * v * ((k : ℝ) - τ) ^ 2)) := by
  have hπ := Real.pi_pos
  have h := summable_theta (u := 1 / (4 * π ^ 2 * v)) (by positivity) τ
  refine h.congr fun k => ?_
  congr 1
  have h2 := hπ.ne'
  have h3 := hv.ne'
  field_simp
  ring

/-- Poisson summation with a character, any centre. -/
theorem char_sum_norm_le {v : ℝ} (hv : 0 < v) (μ : ℝ) (t : Fq) :
    ‖∑' n : ℤ, (N v ((n : ℝ) - μ) : ℂ) * ψ (t * (n : Fq))‖ ≤ th (dualVar v) t := by
  simp_rw [one_psi_eq]
  rw [one_poisson hv μ ((t.val : ℝ) / q), th_dual hv]
  have hn : ∀ k : ℤ, ‖(Real.exp (-(2 * π ^ 2 * v * ((k : ℝ) - (t.val : ℝ) / q) ^ 2)) : ℂ) *
      Complex.exp (((-(2 * π * μ * ((k : ℝ) - (t.val : ℝ) / q)) : ℝ) : ℂ) * Complex.I)‖ =
      Real.exp (-(2 * π ^ 2 * v * ((k : ℝ) - (t.val : ℝ) / q) ^ 2)) := by
    intro k
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (norm_tsum_le_tsum_norm ((summable_th_dual hv _).congr fun k => (hn k).symm)).trans ?_
  simp_rw [hn]
  exact le_rfl

/-- At centre 0 the character sum equals the dual sum. -/
theorem char_sum_centre_zero {v : ℝ} (hv : 0 < v) (t : Fq) :
    ∑' n : ℤ, (N v (n : ℝ) : ℂ) * ψ (t * (n : Fq)) = (th (dualVar v) t : ℂ) := by
  have h := one_poisson hv 0 ((t.val : ℝ) / q)
  simp_rw [one_psi_eq]
  simp only [sub_zero, mul_zero, zero_mul, neg_zero, Complex.ofReal_zero, Complex.exp_zero,
    mul_one] at h
  rw [h, th_dual hv, Complex.ofReal_tsum]

theorem char_sum_zero_sub {v : ℝ} (hv : 0 < v) (μ : ℝ) :
    |∑' n : ℤ, N v ((n : ℝ) - μ) - 1| ≤ th (dualVar v) 0 - 1 := by
  have hpos : 0 < 2 * π * v := by have := Real.pi_pos; positivity
  have hs : 0 < √(2 * π * v) := Real.sqrt_pos.2 hpos
  have h1 : ∑' n : ℤ, N v ((n : ℝ) - μ) = theta v μ / √(2 * π * v) := by
    unfold N theta
    rw [tsum_div_const]
  rw [h1, th_zero (dualVar_pos hv), dualVar_dualVar hv, add_sub_cancel_left]
  have h2 := abs_theta_sub_le hv μ
  have h3 : theta v μ / √(2 * π * v) - 1 = (theta v μ - √(2 * π * v)) / √(2 * π * v) := by
    field_simp
  rw [h3, abs_div, abs_of_pos hs, div_le_iff₀ hs]
  linarith

theorem one_cast_res (b : Fq) (k : ℤ) : ((((q : ℤ) * k + (b.val : ℤ) : ℤ)) : Fq) = b := by
  rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, zero_mul,
    zero_add, ZMod.natCast_zmod_val]

/-- The integers are the pairs (residue, quotient). -/
def oneResEquiv : Fq × ℤ ≃ ℤ where
  toFun p := (q : ℤ) * p.2 + (p.1.val : ℤ)
  invFun n := ((n : Fq), n / (q : ℤ))
  left_inv := by
    rintro ⟨b, k⟩
    have hb : (b.val : ℤ) < (q : ℤ) := by exact_mod_cast ZMod.val_lt b
    have hb0 : (0 : ℤ) ≤ (b.val : ℤ) := Int.natCast_nonneg _
    have hQ : (0 : ℤ) < (q : ℤ) := by norm_num [q]
    refine Prod.ext ?_ ?_
    · exact one_cast_res b k
    · show ((q : ℤ) * k + (b.val : ℤ)) / (q : ℤ) = k
      rw [add_comm, Int.add_mul_ediv_left _ _ hQ.ne', Int.ediv_eq_zero_of_lt hb0 hb, zero_add]
  right_inv := by
    intro n
    show (q : ℤ) * (n / (q : ℤ)) + (((n : Fq).val : ℕ) : ℤ) = n
    rw [ZMod.val_intCast]
    exact Int.mul_ediv_add_emod n q

theorem one_tsum_res {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {g : ℤ → E}
    (hg : Summable g) :
    ∑' n : ℤ, g n = ∑ b : Fq, ∑' k : ℤ, g ((q : ℤ) * k + (b.val : ℤ)) := by
  have hs : Summable (g ∘ oneResEquiv) := (oneResEquiv.summable_iff).2 hg
  rw [← oneResEquiv.tsum_eq g]
  have := hs.tsum_prod
  simp only [Function.comp] at this
  rw [this, tsum_fintype]
  rfl

/-- A sum over ℤ, grouped by residue mod q. -/
theorem tsum_int_eq_sum_res {g : ℤ → ℂ} (hg : Summable g) :
    ∑' n : ℤ, g n = ∑ b : Fq, ∑' k : ℤ, g ((q : ℤ) * k + (b.val : ℤ)) := one_tsum_res hg

theorem one_norm_psi (x : Fq) : ‖ψ x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

/-- The finite Fourier expansion of th u, with nonnegative coefficients. -/
theorem th_fourier {u : ℝ} (hu : 0 < u) (t : Fq) :
    (th u t : ℂ) = ∑ b : Fq, ((th (dualVar u) b / √(2 * π * dualVar u) : ℝ) : ℂ) * ψ (t * b) := by
  have hv := dualVar_pos hu
  have h := char_sum_centre_zero hv t
  rw [dualVar_dualVar hu] at h
  have hsum : Summable fun n : ℤ => (N (dualVar u) (n : ℝ) : ℂ) * ψ (t * (n : Fq)) := by
    refine Summable.of_norm ?_
    have h0 := summable_N hv 0
    refine h0.congr fun n => ?_
    rw [norm_mul, one_norm_psi, mul_one, Complex.norm_real, Real.norm_of_nonneg (one_N_nonneg _ _),
      sub_zero]
  rw [← h, tsum_int_eq_sum_res hsum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hc : ∀ k : ℤ, ((((q : ℤ) * k + (b.val : ℤ) : ℤ)) : Fq) = b := one_cast_res b
  simp_rw [hc]
  rw [tsum_mul_right, ← Complex.ofReal_tsum]
  congr 2
  unfold th N
  rw [← tsum_div_const]
  refine tsum_congr fun k => ?_
  push_cast
  rfl

theorem th_le_th_zero {u : ℝ} (hu : 0 < u) (t : Fq) : th u t ≤ th u 0 := by
  have hc : ∀ b : Fq, 0 ≤ th (dualVar u) b / √(2 * π * dualVar u) := fun b =>
    div_nonneg (th_nonneg _ _) (Real.sqrt_nonneg _)
  have h0 : th u 0 = ∑ b : Fq, th (dualVar u) b / √(2 * π * dualVar u) := by
    have := th_fourier hu 0
    simp only [zero_mul, AddChar.map_zero_eq_one, mul_one] at this
    exact_mod_cast this
  have h1 : th u t = ‖(th u t : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (th_nonneg _ _)]
  rw [h1, th_fourier hu t, h0]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
  rw [norm_mul, one_norm_psi, mul_one, Complex.norm_real, Real.norm_of_nonneg (hc b)]

theorem sum_th {u : ℝ} (hu : 0 < u) : ∑ t : Fq, th u t = theta u 0 := by
  unfold theta
  rw [one_tsum_res (summable_theta hu 0)]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold th
  refine tsum_congr fun k => ?_
  push_cast
  rw [sub_zero]

end Common.Smoothing
