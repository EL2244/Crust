import Rime.Proof.Figures.Normal
import Rime.Proof.Figures.Plan
noncomputable section
namespace Rime.Constants
open Classical Shared.Games Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

theorem integrable_abs : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) :=
  ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs
theorem integrable_id' : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
theorem mean_abs_le : ∫ z, |z| ∂gaussianReal 0 1 ≤ 0.8 := by
  have g := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2) two_pos (by norm_num) (by norm_num)
  have g' : ∫ x in Ioi (0 : ℝ), x * exp (-x ^ 2 / 2) = 1 := by
    have e : (1 / 2 : ℝ) ^ (-(1 + 1) / 2 : ℝ) * (1 / 2) * Gamma ((1 + 1) / 2) = 1 := by norm_num [Real.rpow_neg_one]
    rw [← e, ← g]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [Real.rpow_one, Real.rpow_two]; congr 2; ring
  have a := integral_comp_abs (f := fun x => x * exp (-x ^ 2 / 2))
  rw [g'] at a
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e : ∀ x : ℝ, gaussianPDFReal 0 1 x • |x| = (√(2 * π))⁻¹ * (|x| * exp (-|x| ^ 2 / 2)) := fun x => by
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero, sq_abs]; ring
  simp only [e]
  rw [integral_const_mul, a]
  have : (2.5 : ℝ) ≤ √(2 * π) := Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_d2])
  rw [inv_mul_le_iff₀ (by positivity)]; linarith

theorem slope_le {φ : ℝ} (hφ : 0 ≤ φ) {l l' : ℝ} (h : l ≤ l') :
    max (φ - exp l') 0 ≤ max (φ - exp l) 0 ∧ max (φ - exp l) 0 ≤ max (φ - exp l') 0 + φ * (l' - l) := by
  refine ⟨max_le_max (by linarith [exp_le_exp.2 h]) le_rfl, max_le ?_ (by positivity)⟩
  rcases le_total (exp l') φ with c | c
  · have := add_one_le_exp (l - l')
    have e : exp l = exp l' * exp (l - l') := by rw [← exp_add]; ring_nf
    have := le_max_left (φ - exp l') 0
    nlinarith [exp_pos l']
  · have := add_one_le_exp (l - l')
    have e : exp l = exp l' * exp (l - l') := by rw [← exp_add]; ring_nf
    have := le_max_right (φ - exp l') 0
    nlinarith [exp_pos (l - l')]
theorem slope {φ : ℝ} (hφ : 0 ≤ φ) (l l' : ℝ) : |max (φ - exp l) 0 - max (φ - exp l') 0| ≤ φ * |l - l'| := by
  rcases le_total l l' with h | h
  · obtain ⟨a, b⟩ := slope_le hφ h
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
  · obtain ⟨a, b⟩ := slope_le hφ h
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith

theorem put_slope {φ : ℝ} (hφ : 0 ≤ φ) (μ μ' B B' : ℝ) :
    |put φ μ B - put φ μ' B'| ≤ φ * (|μ - μ'| + 0.8 * |B - B'|) := by
  rw [put, put, ← integral_sub (integrable_put hφ μ B) (integrable_put hφ μ' B')]
  have i : Integrable (fun z : ℝ => φ * (|μ - μ'| + |B - B'| * |z|)) (gaussianReal 0 1) :=
    ((integrable_const _).add (integrable_abs.const_mul _)).const_mul _
  refine (norm_integral_le_of_norm_le (f := fun z => max (φ - exp (μ - B * z)) 0 - max (φ - exp (μ' - B' * z)) 0) i
    (ae_of_all _ fun z => (slope hφ _ _).trans ?_)).trans ?_
  · gcongr
    rw [← abs_mul, show μ - B * z - (μ' - B' * z) = (μ - μ') - (B - B') * z by ring]; exact abs_sub _ _
  · rw [integral_const_mul, integral_add (integrable_const _) (integrable_abs.const_mul _), integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [mul_comm (0.8 : ℝ)]; gcongr; exact mean_abs_le

theorem grow {B B' : ℝ} (hB : 0 ≤ B) (h : B ≤ B') (μ : ℝ) (F : ℝ → ℝ≥0∞) (hF : Measurable F)
    (noise : ∀ a T, F a ≤ nv T fun u => F (a - T ^ 2 / 2 - u)) :
    (nv B fun y => F (μ - B ^ 2 / 2 - y)) ≤ nv B' fun y => F (μ - B' ^ 2 / 2 - y) := by
  have t : √(B' ^ 2 - B ^ 2) ^ 2 = B' ^ 2 - B ^ 2 := Real.sq_sqrt (by nlinarith)
  have e : √(B ^ 2 + √(B' ^ 2 - B ^ 2) ^ 2) = B' := by rw [t, add_sub_cancel, Real.sqrt_sq (hB.trans h)]
  have j := nv_nv B √(B' ^ 2 - B ^ 2) (f := fun y => F (μ - B' ^ 2 / 2 - y)) (hF.comp (by fun_prop))
  rw [e] at j; rw [← j]
  refine nv_mono B fun y => (noise _ √(B' ^ 2 - B ^ 2)).trans (le_of_eq ?_)
  congr 1; funext u; congr 1; rw [t]; ring

theorem put_pos {φ B : ℝ} (hφ : 0 < φ) (hB : 0 < B) (μ : ℝ) : 0 < put φ μ B := by
  refine (integral_pos_iff_support_of_nonneg (f := fun z => max (φ - exp (μ - B * z)) 0) (fun _ => le_max_right _ _)
    (integrable_put hφ.le μ B)).2 ?_
  have s : Ioi ((μ - log φ) / B) ⊆ Function.support fun z => max (φ - exp (μ - B * z)) 0 := fun z hz => by
    have : μ - B * z < log φ := by have := (div_lt_iff₀ hB).1 hz; linarith
    have := (exp_lt_exp.2 this).trans_eq (exp_log hφ)
    exact (lt_max_of_lt_left (by linarith)).ne'
  refine lt_of_lt_of_le (pos_iff_ne_zero.2 fun h => ?_) (measure_mono s)
  simpa using gaussianReal_absolutelyContinuous' 0 one_ne_zero h

theorem put_le {φ μ B : ℝ} (hφ : 0 ≤ φ) (hB : 0 ≤ B) (h : log φ ≤ μ + B ^ 2) : put φ μ B ≤ φ * (B ^ 2 + B) := by
  have i : Integrable (fun z : ℝ => φ * (B ^ 2 + B * |z|)) (gaussianReal 0 1) :=
    ((integrable_const _).add (integrable_abs.const_mul _)).const_mul _
  refine (integral_mono (integrable_put hφ μ B) i fun z => max_le ?_ (by positivity)).trans ?_
  · rcases hφ.eq_or_lt with rfl | p
    · simpa using (exp_pos _).le
    · have := add_one_le_exp (μ - B * z - log φ)
      have e : exp (μ - B * z) = φ * exp (μ - B * z - log φ) := by rw [exp_sub _ (log φ), exp_log p]; field_simp
      have := mul_le_mul_of_nonneg_left (le_abs_self z) hB
      rw [e]; nlinarith
  · rw [integral_const_mul, integral_add (integrable_const _) (integrable_abs.const_mul _), integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have := mean_abs_le
    gcongr; nlinarith

theorem call_le {φ μ B : ℝ} (hφ : 0 ≤ φ) (hB : 0 ≤ B) (h1 : φ ≤ 1) (hμ : μ ≤ 0) (h2 : B ≤ 1 / 2) :
    call φ μ B ≤ φ * (2 * B) := by
  have i1 : Integrable (fun z : ℝ => exp (0 - B * z) - 1) (gaussianReal 0 1) := (integrable_exp 0 B).sub (integrable_const 1)
  have i2 : Integrable (fun z : ℝ => B * z + B * |z|) (gaussianReal 0 1) :=
    (integrable_id'.const_mul _).add (integrable_abs.const_mul _)
  refine (integral_mono (integrable_call φ μ B) ((i1.add i2).const_mul φ) fun z => ?_).trans ?_
  · have a := add_one_le_exp (0 - B * z)
    have b : exp (μ - B * z) ≤ exp (0 - B * z) := exp_le_exp.2 (by linarith)
    have c := mul_le_mul_of_nonneg_left (neg_abs_le z) hB
    have d := mul_nonneg hB (abs_nonneg z)
    simp only [Pi.add_apply]
    exact max_le (by nlinarith) (mul_nonneg hφ (by linarith))
  · have m : ∫ z, exp (0 - B * z) ∂gaussianReal 0 1 = exp (B ^ 2 / 2) := by
      have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (-B)
      simpa [mgf] using this
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add i1 i2, integral_sub (integrable_exp 0 B) (integrable_const 1),
      integral_add (integrable_id'.const_mul _) (integrable_abs.const_mul _), integral_const_mul, integral_const_mul, m,
      integral_id_gaussianReal]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have := mean_abs_le
    have e := (abs_le.1 (Real.abs_exp_sub_one_le (x := B ^ 2 / 2) (by rw [abs_of_nonneg (by positivity)]; nlinarith))).2
    rw [abs_of_nonneg (by positivity)] at e
    gcongr; nlinarith

theorem puts : Puts := fun φ μ μ' B B' hφ hB hB' => by
  refine ⟨fun h => ⟨integral_mono (integrable_put hφ _ _) (integrable_put hφ _ _) fun z => (slope_le hφ (by linarith)).1,
      integral_mono (integrable_call _ _ _) (integrable_call _ _ _) fun z => ?_⟩, put_slope hφ _ _ _ _, put_nonneg _ _ _,
    call_nonneg _ _ _, fun h => ⟨?_, ?_⟩, fun p b => put_pos p b μ, put_le hφ hB, call_le hφ hB⟩
  · dsimp only; gcongr
  · rw [← ENNReal.ofReal_le_ofReal_iff (put_nonneg _ _ _), ofReal_put hφ, ofReal_put hφ]
    exact grow hB h μ (fun a => .ofReal (φ - exp a)) (by fun_prop) (put_noise φ)
  · rw [← ENNReal.ofReal_le_ofReal_iff (call_nonneg _ _ _), ofReal_call, ofReal_call]
    exact grow hB h μ (fun a => .ofReal (φ * exp a - 1)) (by fun_prop) (call_noise hφ)
end Rime.Constants
