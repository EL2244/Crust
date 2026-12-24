import LowerBounds.Reject.Placed.Proof.Test
/-! # The ratio of Gaussian weights at a real shift: its mean and its moments -/
noncomputable section
namespace LowerBounds.Reject.Placed.Shared
open MeasureTheory ProbabilityTheory Real Finset Function Common Common.Gauss LowerBounds.Reject.Discrete
open Gauss (seen form)
open scoped ENNReal NNReal

variable {T R n : ℕ} {D : Type} {ι : Type} [Fintype ι]

/-- The weight of `y + v` over the weight of `y`, at widths `s`. -/
def rat (s v : ι → ℝ) (y : ι → ℤ) : ℝ := exp (∑ i, (-(v i / s i ^ 2 * y i) - v i ^ 2 / s i ^ 2 / 2))

theorem theta_ratio {s : ℝ} (hs : 3 ≤ s) (u : ℝ) : 1 - 1 / 2 ^ 200 ≤ theta s u / theta s 0 := by
  have h0 : 0 < s := by linarith
  have hd : delta 3 ≤ 1 / 2 ^ 202 := delta_three_le.trans (by
    rw [one_div, ← rpow_natCast, ← rpow_neg (by norm_num)]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  have h1 := (theta_mem (a := 3) (by norm_num) hs u).1
  have h2 := (theta_mem (a := 3) (by norm_num) hs 0).2
  have hk : 0 < s * √(2 * π) := by positivity
  have d0 := delta_nonneg 3
  rw [le_div_iff₀ (theta_pos h0 0)]
  refine le_trans (mul_le_mul_of_nonneg_left h2 (by norm_num)) (le_trans ?_ h1)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith) hk.le

/-- On a shifted grid the ratio has mean nearly 1. -/
theorem rat_mean {s : ι → ℝ} (hs : ∀ i, 3 ≤ s i) (v : ι → ℝ) :
    ENNReal.ofReal ((1 - 1 / 2 ^ 200) ^ Fintype.card ι) ≤ ∫⁻ y, ENNReal.ofReal (rat s v y) ∂gvec s 0 := by
  simp_rw [rat, exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
  rw [lintegral_gvec_prod _ _ fun i x => .ofReal (exp (-(v i / s i ^ 2 * x) - v i ^ 2 / s i ^ 2 / 2)),
    ENNReal.ofReal_pow (by norm_num), ← card_univ, ← prod_const]
  refine prod_le_prod' fun i _ => ?_
  have h0 : s i ≠ 0 := (show 0 < s i by linarith [hs i]).ne'
  rw [Pi.zero_apply, mean_exp_eq h0 h0 0 (-v i) 0 _ fun x => by field_simp; ring, exp_zero, one_mul]
  exact ENNReal.ofReal_le_ofReal (theta_ratio (hs i) _)

theorem rat_moment {s : ι → ℝ} (hs : ∀ i, s i ≠ 0) (v : ι → ℝ) (k : ℕ) :
    ∫⁻ y, ENNReal.ofReal (rat s v y ^ (k + 1)) ∂gvec s 0 ≤
      .ofReal (exp ((k ^ 2 + k) * (∑ i, v i ^ 2 / s i ^ 2) / 2)) := by
  obtain ⟨q, hq⟩ : ∃ q, q = ∑ i, v i ^ 2 / s i ^ 2 := ⟨_, rfl⟩
  let a : ι → ℝ := fun i => -(k + 1) * (v i / s i ^ 2)
  have e1 : ∀ y, rat s v y ^ (k + 1) = exp (-((k + 1) * q / 2)) * exp (∑ i, a i * y i) := fun y => by
    rw [rat, ← exp_nat_mul, ← exp_add, sum_sub_distrib, sum_neg_distrib, ← sum_div, ← hq]
    simp only [a, mul_assoc, ← mul_sum]; push_cast; ring_nf
  have e2 : ∑ i, a i ^ 2 * s i ^ 2 = (k + 1) ^ 2 * q := by
    rw [hq, mul_sum]; exact sum_congr rfl fun i _ => by have := hs i; simp only [a]; field_simp
  simp_rw [e1, ENNReal.ofReal_mul (exp_pos _).le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hq]
  refine (mul_le_mul_right (mgf_gvec_zero hs a) _).trans (le_of_eq ?_)
  rw [e2, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; ring

theorem share_inner {M : Model T R n D} (ρ : Fin T → Fin R → ℝ) (j : Fin T) (d : D) (h : M.PiecesOk)
    (x : Gauss.Vec R n) (s : ℕ) :
    ∫⁻ y, ENNReal.ofReal (rat (fun i => M.piece j i.1) ((M.same ρ).mul d x) y ^ (s + 1)) ∂gaussVec n (M.piece j) ≤
      ∫⁻ g, .ofReal (exp (∑ i, √((s : ℝ) ^ 2 + s) * (M.same ρ).coef j d g i * x i)) ∂(M.same ρ).pieceDist j := by
  have hv := Model.piece_ne j h
  have ht2 : √((s : ℝ) ^ 2 + s) ^ 2 = s ^ 2 + s := sq_sqrt (by positivity)
  generalize √((s : ℝ) ^ 2 + s) = t at ht2
  have e3 : ∀ g, ∑ i, t * (M.same ρ).coef j d g i * x i =
      ∑ i, t * (M.same ρ).mul d x i / M.piece j i.1 ^ 2 * g i := fun g => by
    have := (M.same ρ).sum_coef j d g x
    simp only [mul_assoc, ← mul_sum]
    rw [← this, mul_sum]
    exact sum_congr rfl fun i _ => by rw [Model.same_var ρ j h]; ring
  generalize (M.same ρ).mul d x = v at e3
  have e4 : ∑ i, (t * v i / M.piece j i.1 ^ 2) ^ 2 * ((M.same ρ).pieceVar j i.1 : ℝ) =
      (s ^ 2 + s) * ∑ i, v i ^ 2 / M.piece j i.1 ^ 2 := by
    rw [mul_sum, ← ht2]
    exact sum_congr rfl fun i _ => by have := hv i.1; rw [Model.same_var ρ j h]; field_simp
  simp_rw [e3]
  rw [Gauss.Model.pieceDist, mgf_pi (fun i : Fin R × Fin n => (M.same ρ).pieceVar j i.1), e4, gaussVec_eq]
  exact rat_moment (s := fun i : Fin R × Fin n => M.piece j i.1) (fun i => hv i.1) v s

theorem coef_sq (M : Model T R n D) (ρ : Fin T → Fin R → ℝ) (j : Fin T) (d : D) (g : Gauss.Vec R n) (s : ℕ) :
    ENNReal.ofReal (exp ((∑ i, (√((s : ℝ) ^ 2 + s) * (M.same ρ).coef j d g i) ^ 2 * ρ j i.1 ^ 2) / 2)) =
      ∏ r, ENNReal.ofReal (exp ((s ^ 2 + s) / 2 * (M.same ρ).factor j r * seen ((M.same ρ).chal d) fun a => g (r, a))) := by
  have ht2 : √((s : ℝ) ^ 2 + s) ^ 2 = s ^ 2 + s := sq_sqrt (by positivity)
  have e5 := (M.same ρ).sum_coef_sq j d g
  simp only [Real.coe_toNNReal _ (sq_nonneg _)] at e5
  rw [← ENNReal.ofReal_prod_of_nonneg fun r _ => (exp_pos _).le, ← exp_sum]
  simp only [mul_pow, mul_assoc, ← mul_sum, ht2]
  rw [show ∑ i, (M.same ρ).coef j d g i ^ 2 * ρ j i.1 ^ 2 = _ from e5, mul_div_right_comm, form]

theorem seen_moment {M : Model T R n D} (ρ : Fin T → Fin R → ℝ) (j : Fin T) (d : D) (h : M.PiecesOk) {top k : ℝ}
    (ht : 0 < top) (h1 : ∑ a, ∑ b, (M.chal d a b : ℝ) ^ 2 ≤ 2 * top * k)
    (h2 : ∀ v : Fin n → ℝ, seen (fun a b => (M.chal d a b : ℝ)) v ≤ top * ∑ a, v a ^ 2) (s : ℕ)
    (hs : ∀ r, (s ^ 2 + s) * (ρ j r ^ 2 / M.piece j r ^ 2) * top < 1) :
    ∫⁻ g, ∏ r, ENNReal.ofReal (exp ((s ^ 2 + s) / 2 * (M.same ρ).factor j r * seen ((M.same ρ).chal d) fun a => g (r, a)))
      ∂(M.same ρ).pieceDist j ≤ .ofReal (∏ r, (1 - (s ^ 2 + s) * (ρ j r ^ 2 / M.piece j r ^ 2) * top) ^ (-k)) := by
  have hf : ∀ r, Measurable fun y : Fin n → ℝ =>
      ENNReal.ofReal (exp ((s ^ 2 + s) / 2 * (M.same ρ).factor j r * seen ((M.same ρ).chal d) y)) := fun r => by
    unfold seen; fun_prop
  have hc' := Measure.infinitePi_map_curry (fun (r : Fin R) (_ : Fin n) => gaussianReal 0 ((M.same ρ).pieceVar j r))
  simp only [Measure.infinitePi_eq_pi] at hc'
  have := Gauss.lintegral_pi_prod (fun r : Fin R => Measure.pi fun _ : Fin n => gaussianReal 0 ((M.same ρ).pieceVar j r)) hf
  rw [← hc', lintegral_map_equiv] at this
  refine this.trans_le ?_
  rw [ENNReal.ofReal_prod_of_nonneg fun r _ => rpow_nonneg (sub_pos.2 (hs r)).le _]
  refine prod_le_prod' fun r _ => ?_
  have e : 2 * ((s ^ 2 + s) / 2 * (M.same ρ).factor j r * (M.same ρ).pieceVar j r) * top =
      (s ^ 2 + s) * (ρ j r ^ 2 / M.piece j r ^ 2) * top := by
    have := Model.piece_ne j h r
    rw [Gauss.Model.factor, Model.same_var ρ j h]; simp only [Model.same]; field_simp
  rw [← e]
  exact mgf_top ((M.same ρ).chal d) _ ht (mul_nonneg (by positivity) ((M.same ρ).factor_nonneg j r)) (e ▸ hs r) h1 h2

/-- The moment over a random real share whose tails are no heavier than Gaussians of widths `ρ`. -/
theorem share_moment {M : Model T R n D} (ρ : Fin T → Fin R → ℝ) (j : Fin T) (d : D) (h : M.PiecesOk) {X : Type}
    [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X] (ν : Measure X) [IsProbabilityMeasure ν]
    (sh : X → Gauss.Vec R n) (hm : ∀ t : Fin R × Fin n → ℝ, ∫⁻ x, .ofReal (exp (∑ i, t i * sh x i)) ∂ν ≤
      .ofReal (exp ((∑ i, t i ^ 2 * ρ j i.1 ^ 2) / 2))) {top k : ℝ} (ht : 0 < top)
    (h1 : ∑ a, ∑ b, (M.chal d a b : ℝ) ^ 2 ≤ 2 * top * k)
    (h2 : ∀ v : Fin n → ℝ, seen (fun a b => (M.chal d a b : ℝ)) v ≤ top * ∑ a, v a ^ 2) (s : ℕ)
    (hs : ∀ r, (s ^ 2 + s) * (ρ j r ^ 2 / M.piece j r ^ 2) * top < 1) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (rat (fun i => M.piece j i.1) ((M.same ρ).mul d (sh x)) y ^ (s + 1))
      ∂gaussVec n (M.piece j) ∂ν ≤
      .ofReal (∏ r, (1 - (s ^ 2 + s) * (ρ j r ^ 2 / M.piece j r ^ 2) * top) ^ (-k)) := by
  have hg : ∀ x, Measurable fun g =>
      ENNReal.ofReal (exp (∑ i, √((s : ℝ) ^ 2 + s) * (M.same ρ).coef j d g i * sh x i)) := fun x => by
    unfold Gauss.Model.coef; fun_prop
  have : IsProbabilityMeasure ((M.same ρ).pieceDist j) := by unfold Gauss.Model.pieceDist; infer_instance
  refine (lintegral_mono fun x => share_inner ρ j d h (sh x) s).trans ?_
  refine (lintegral_lintegral_swap (μ := ν) (ν := (M.same ρ).pieceDist j)
    (f := fun (x : X) g => ENNReal.ofReal (exp (∑ i, √((s : ℝ) ^ 2 + s) * (M.same ρ).coef j d g i * sh x i)))
    (measurable_from_prod_countable_right hg).aemeasurable).trans_le ?_
  exact (lintegral_mono fun g => (hm fun i => √((s : ℝ) ^ 2 + s) * (M.same ρ).coef j d g i).trans
    (coef_sq M ρ j d g s).le).trans (seen_moment ρ j d h ht h1 h2 s hs)

theorem state_mean {M : Model T R n D} (j : Fin T) (h : M.PiecesOk) (v : Vec R n → Fin R × Fin n → ℝ) :
    ENNReal.ofReal ((1 - 1 / 2 ^ 200) ^ Fintype.card (Fin R × Fin n)) ≤
      ∫⁻ x, ENNReal.ofReal (rat (fun i => M.piece j i.1) (v x.1) x.2) ∂M.stateDist j := by
  rw [Model.stateDist, lintegral_prod _ (measurable_of_countable _).aemeasurable]
  calc _ = ∫⁻ _, ENNReal.ofReal ((1 - 1 / 2 ^ 200) ^ Fintype.card (Fin R × Fin n)) ∂M.keyDist j := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ _ := lintegral_mono fun u => rat_mean (s := fun i : Fin R × Fin n => M.piece j i.1) (fun i => h.2.1 j i.1) (v u)

/-- Independent coefficients with light tails. -/
theorem vec_mgf {keys : Fin R → PMF ℤ} {v : Fin R → ℝ} (hl : ∀ r, Light (keys r) (v r)) (t : Fin R × Fin n → ℝ) :
    ∫⁻ u : Vec R n, .ofReal (exp (∑ i, t i * u i)) ∂(Measure.pi fun rk : Fin R × Fin n => (keys rk.1).toMeasure) ≤
      .ofReal (exp ((∑ i, t i ^ 2 * v i.1) / 2)) := by
  simp_rw [exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
  rw [Discrete.lintegral_pi_prod _ (f := fun i (x : ℤ) => ENNReal.ofReal (exp (t i * x)))
    fun i => measurable_of_countable _]
  simp_rw [lintegral_toMeasure]
  refine (prod_le_prod' fun i _ => hl i.1 (t i)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, sum_div]

end LowerBounds.Reject.Placed.Shared
