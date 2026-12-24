import DiscreteGaussianTails
import LatticeFold.ShortGame
import LatticeFold.Kernels
/-! Character sums of uniform vectors, of discrete Gaussian noise and of a real Gaussian vector. -/
open scoped InnerProductSpace Real
open Finset Matrix ZMod
noncomputable section
namespace LatticeFold
open Classical LatticeThetaSums IntegerGaussian
variable {p : ℕ} [NeZero p] {μ : Type} [Fintype μ] {σ : ℝ}

theorem w_chi (h : 0 < σ) (j : ℤ) : w (1 / (2 * π * σ ^ 2)) 0 j = Real.exp (-(j : ℝ) ^ 2 / (2 * σ ^ 2)) := by
  have := Real.pi_pos
  rw [w]; congr 1; field_simp; ring
theorem w_theta (x : ℝ) (j : ℤ) : w (1 / (1 / (2 * π * σ ^ 2))) x j = Real.exp (-(2 * π ^ 2 * σ ^ 2 * (j - x) ^ 2)) := by
  rw [w, one_div_one_div]; congr 1; ring
theorem theta_sm (h : 0 < σ) (x : ℝ) : Summable fun j : ℤ => Real.exp (-(2 * π ^ 2 * σ ^ 2 * (j - x) ^ 2)) := by
  have := Real.pi_pos
  exact (w_sum (1 / (1 / (2 * π * σ ^ 2))) x (by positivity)).congr (w_theta x)
theorem gauss_sm (h : 0 < σ) : Summable fun j : ℤ => Real.exp (-(j : ℝ) ^ 2 / (2 * σ ^ 2)) := by
  have := Real.pi_pos
  exact (w_sum (1 / (2 * π * σ ^ 2)) 0 (by positivity)).congr (w_chi h)
theorem gauss_pos (h : 0 < σ) : 0 < ∑' j : ℤ, Real.exp (-(j : ℝ) ^ 2 / (2 * σ ^ 2)) :=
  (gauss_sm h).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)
theorem chi_nn (σ : ℝ) (j : ℤ) : 0 ≤ chi σ j := div_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ => (Real.exp_pos _).le)
theorem chi_sum (h : 0 < σ) : HasSum (chi σ) 1 := by
  have := (gauss_sm h).hasSum.div_const (∑' j : ℤ, Real.exp (-(j : ℝ) ^ 2 / (2 * σ ^ 2)))
  rwa [div_self (gauss_pos h).ne'] at this
theorem chi_char (h : 0 < σ) (x : ℝ) : ∑' j : ℤ, (chi σ j : ℂ) * ee (j * x)
    = ((theta (2 * π ^ 2 * σ ^ 2) x / theta (2 * π ^ 2 * σ ^ 2) 0 : ℝ) : ℂ) := by
  have := Real.pi_pos
  have a := fun x => one (1 / (2 * π * σ ^ 2)) 0 x (by positivity)
  simp only [w_chi h, w_theta, mul_zero, ee0, mul_one, ← Complex.ofReal_tsum] at a
  have b := a 0
  simp only [mul_zero, ee0, mul_one, ← Complex.ofReal_tsum] at b
  simp only [chi, Complex.ofReal_div, div_mul_eq_mul_div, tsum_div_const]
  rw [a, b, mul_div_mul_left]; · rfl
  exact Complex.ofReal_ne_zero.2 (by positivity)
theorem chiMod_nn (σ : ℝ) (r : ZMod p) : 0 ≤ chiMod σ r := tsum_nonneg fun j => by split_ifs; exacts [chi_nn _ _, le_rfl]
theorem chiMod_sum (h : 0 < σ) (f : ZMod p → ℂ) : ∑ r, (chiMod σ r : ℂ) * f r = ∑' j : ℤ, (chi σ j : ℂ) * f j := by
  have s : ∀ r : ZMod p, Summable fun j : ℤ => if (j : ZMod p) = r then chi σ j else 0 := fun r =>
    (chi_sum h).summable.of_nonneg_of_le (fun j => by split_ifs; exacts [chi_nn _ _, le_rfl])
      fun j => by split_ifs; exacts [le_rfl, chi_nn _ _]
  simp only [chiMod, Complex.ofReal_tsum, ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum fun r _ => (Complex.summable_ofReal.2 (s r)).mul_right _]
  refine tsum_congr fun j => ?_
  rw [sum_eq_single (j : ZMod p) (fun r _ e => by simp [e.symm]) (by simp)]; simp
theorem chiMod_one (h : 0 < σ) : ∑ r : ZMod p, chiMod σ r = 1 := by
  have := chiMod_sum (p := p) h fun _ => 1
  simp only [mul_one, ← Complex.ofReal_tsum, (chi_sum h).tsum_eq] at this
  exact_mod_cast this
theorem chiMod_char (h : 0 < σ) (a : ℤ) : ∑ r : ZMod p, (chiMod σ r : ℂ) * stdAddChar (r * (a : ZMod p))
    = ((theta (2 * π ^ 2 * σ ^ 2) (a / p) / theta (2 * π ^ 2 * σ ^ 2) 0 : ℝ) : ℂ) := by
  rw [chiMod_sum h, ← chi_char h]
  refine tsum_congr fun j => ?_
  rw [← Int.cast_mul, stdAddChar_coe, ee]; push_cast; ring_nf

theorem char_dot (u d : μ → ZMod p) : stdAddChar (u ⬝ᵥ d) = ∏ i, stdAddChar (u i * d i) := by
  rw [dotProduct]
  induction (univ : Finset μ) using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]
theorem prodw_one {α : Type} [Fintype α] {v : α → ℝ} (h : ∑ r, v r = 1) : ∑ ε : μ → α, prodw v ε = 1 := by
  have := Finset.prod_univ_sum (fun _ : μ => univ) fun _ r => v r
  simp only [h, prod_const_one, Fintype.piFinset_univ] at this
  exact this.symm
theorem noise_char (h : 0 < σ) (a : μ → ℤ) :
    ∑ ε : μ → ZMod p, (prodw (chiMod σ) ε : ℂ) * stdAddChar (ε ⬝ᵥ fun i => (a i : ZMod p))
      = ∏ i, ((theta (2 * π ^ 2 * σ ^ 2) (a i / p) / theta (2 * π ^ 2 * σ ^ 2) 0 : ℝ) : ℂ) := by
  simp only [← chiMod_char h, Finset.prod_univ_sum, Fintype.piFinset_univ, char_dot, prodw, prod_mul_distrib,
    Complex.ofReal_prod]
theorem unif_char (d : μ → ZMod p) (hd : d ≠ 0) : ∑ u : μ → ZMod p, stdAddChar (u ⬝ᵥ d) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hd
  have := Finset.prod_univ_sum (fun _ : μ => univ) fun i (r : ZMod p) => stdAddChar (r * d i)
  simp only [char_dot, Fintype.piFinset_univ] at this ⊢
  rw [← this]
  exact prod_eq_zero (mem_univ i) (by rw [AddChar.sum_mulShift _ (isPrimitive_stdAddChar p), if_neg (show d i ≠ 0 from hi), Nat.cast_zero])

theorem angle_add (e y y' : EuclideanSpace ℝ μ) : angle p σ e (y + y') = angle p σ e y + angle p σ e y' := by
  simp only [angle, inner_add_right]; ring
theorem angle_cont (y : EuclideanSpace ℝ μ) : Continuous fun e => angle p σ e y := by unfold angle; fun_prop
theorem cos_int (y : EuclideanSpace ℝ μ) :
    MeasureTheory.Integrable (fun e => Real.cos (angle p σ e y)) (ProbabilityTheory.stdGaussian _) :=
  .of_bound (Real.continuous_cos.comp (angle_cont y)).aestronglyMeasurable 1 (.of_forall fun _ => Real.abs_cos_le_one _)
theorem cos_mean (y : EuclideanSpace ℝ μ) :
    ∫ e, Real.cos (angle p σ e y) ∂ProbabilityTheory.stdGaussian _ = damp p σ y := by
  have a := congrArg Complex.re (ProbabilityTheory.charFun_stdGaussian ((2 * π * σ / p) • y))
  rw [MeasureTheory.charFun_apply, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
    Complex.exp_ofReal_re, ← RCLike.re_to_complex, ← integral_re] at a
  · simp only [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re] at a
    rw [damp]
    convert a using 3 with e
    · simp only [angle, inner_smul_left, inner_smul_right, conj_trivial]; ring
    · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  · exact .of_bound (by fun_prop) 1 (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
end LatticeFold
