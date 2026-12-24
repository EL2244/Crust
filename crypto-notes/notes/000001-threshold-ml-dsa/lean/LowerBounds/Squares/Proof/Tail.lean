import LowerBounds.Squares.Statement.Many
import LowerBounds.Squares.Proof.Products

/-!
# One block: pass chance, tails and the ratio of densities
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace LowerBounds.Squares

open MeasureTheory ProbabilityTheory Classical
open scoped ENNReal NNReal

variable {n Run : Type*} [Fintype n] [Fintype Run]

@[fun_prop] lemma measurable_relSq (a : n → ℝ≥0) : Measurable (relSq a) := by unfold relSq; fun_prop

lemma lintegral_exp_ellN (m : n → ℝ) {β T : n → ℝ≥0} (hβ : ∀ i, 0 < β i) (hT : ∀ i, 0 < T i) {φ : (n → ℝ) → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ v, ENNReal.ofReal (Real.exp (ellN m β T v)) * φ v ∂normal T = ∫⁻ v, φ v ∂normalAt m β := by
  rw [normalAt_eq_withDensity _ hβ hT, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hφ]
  rfl

lemma lintegral_exp_add_ellN (k : ℝ) (m : n → ℝ) {β T : n → ℝ≥0} (hβ : ∀ i, 0 < β i) (hT : ∀ i, 0 < T i) :
    ∫⁻ v, ENNReal.ofReal (Real.exp (k + ellN m β T v)) ∂normal T = ENNReal.ofReal (Real.exp k) := by
  have := lintegral_exp_ellN m hβ hT (φ := fun _ => 1) measurable_const
  simp only [mul_one, lintegral_const, measure_univ] at this
  simp_rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos k).le]
  rw [lintegral_const_mul _ (by fun_prop), this, mul_one]

section Bar

variable (a b c : n → ℝ≥0) (h : ℝ≥0)

/-- The variance of the last piece, given the centre and the running sum. -/
def barVar (i : n) : ℝ≥0 := h * c i * b i / (b i + h * a i)

/-- Its mean. -/
def barMean (y z : n → ℝ) (i : n) : ℝ := barVar a b c h i * (y i / b i - a i * z i / (b i * c i))

/-- The logarithm of the density of the running sum, for a known centre. -/
def barLog (y z : n → ℝ) : ℝ :=
  ∑ i, (ell (y i) (b i) (c i) (z i) + barVar a b c h i * (y i / b i - a i * z i / (b i * c i)) ^ 2 / 2 -
    Real.log ((b i + h * a i) / b i) / 2)

@[fun_prop] lemma measurable_barLog (y : n → ℝ) : Measurable (barLog a b c h y) := by unfold barLog; fun_prop

variable {a b c h} (hb : ∀ i, 0 < b i) (hc : ∀ i, a i + b i = c i) (hh : 0 < h)
include hb hc hh

lemma barVar_pos (i : n) : 0 < barVar a b c h i := by
  have := hb i
  have : 0 < c i := hc i ▸ add_pos_of_nonneg_of_pos zero_le (hb i)
  unfold barVar; positivity

lemma bar_ratio (i : n) : ((h * c i : ℝ≥0) : ℝ) / barVar a b c h i = (b i + h * a i) / b i := by
  have h1 : (0 : ℝ) < b i := hb i
  have h2 : (0 : ℝ) < c i := by rw [← hc i]; push_cast; positivity
  have h4 : (0 : ℝ) < h := hh
  simp only [barVar]; push_cast; field_simp

lemma ellN_bar (y z w : n → ℝ) :
    ellN y b c (z + w) = barLog a b c h y z + ellN (barMean a b c h y z) (barVar a b c h) (fun i => h * c i) w := by
  simp only [ellN, barLog, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (0 : ℝ) < b i := hb i
  have h3 : (0 : ℝ) ≤ a i := (a i).2
  have h4 : (0 : ℝ) < h := hh
  have h5 : (c i : ℝ) = a i + b i := by exact_mod_cast (hc i).symm
  simp only [ell, bar_ratio hb hc hh, Pi.add_apply]
  generalize Real.log ((c i : ℝ) / b i) = l1, Real.log ((b i + h * a i : ℝ) / b i) = l2
  simp only [barMean, barVar]
  push_cast
  rw [h5]
  field_simp
  ring

lemma lintegral_bar (y z : n → ℝ) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (ellN y b c (z + w))) ∂noise c h = ENNReal.ofReal (Real.exp (barLog a b c h y z)) := by
  simp_rw [ellN_bar hb hc hh]
  refine lintegral_exp_add_ellN _ _ (barVar_pos hb hc hh) fun i => ?_
  have : 0 < c i := hc i ▸ add_pos_of_nonneg_of_pos zero_le (hb i)
  positivity

lemma ell_bar_le (y z : n → ℝ) (i : n) (w : ℝ) :
    ell (barMean a b c h y z i) (barVar a b c h i) ((h * c i : ℝ≥0) : ℝ) w ≤
      w ^ 2 / (2 * (h * c i)) + Real.log (1 + h * a i / b i) / 2 := by
  have h1 : (0 : ℝ) < b i := hb i
  have h2 : (0 : ℝ) < barVar a b c h i := barVar_pos hb hc hh i
  have e : ((b i : ℝ) + h * a i) / b i = 1 + h * a i / b i := by field_simp
  rw [ell, bar_ratio hb hc hh, e]
  have : 0 ≤ (w - barMean a b c h y z i) ^ 2 / (2 * barVar a b c h i) := by positivity
  push_cast
  linarith

lemma ell_bar_idle (y z : n → ℝ) (i : n) (w : ℝ) (ha : a i = 0) (hy : y i = 0) :
    ell (barMean a b c h y z i) (barVar a b c h i) ((h * c i : ℝ≥0) : ℝ) w = 0 := by
  have h1 : (0 : ℝ) < b i := hb i
  have e : (barVar a b c h i : ℝ) = ((h * c i : ℝ≥0) : ℝ) := by simp only [barVar, ha]; push_cast; field_simp; simp
  rw [ell, bar_ratio hb hc hh, e]
  simp [barMean, ha, hy, h1.ne']

end Bar

variable {a b c s : n → ℝ≥0} {h : ℝ≥0} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, a i + b i = c i) (hh : 0 < h)
  (hs : ∀ i, s i = h * a i ^ 2 / c i)
include ha hb hc hh hs

lemma s_pos (i : n) : 0 < s i := by
  have := ha i
  have : 0 < c i := hc i ▸ add_pos (ha i) (hb i)
  rw [hs]; positivity

/-- The mean of `exp θ` over the shift. -/
lemma lintegral_exp_logRatio (x : n → ℝ) : ∫⁻ v, ENNReal.ofReal (Real.exp (logRatio a x v)) ∂normal s =
    ENNReal.ofReal (Real.exp (gain (fun _ : Unit => a) c h () x)) := by
  have hc0 : ∀ i, 0 < c i := fun i => hc i ▸ add_pos (ha i) (hb i)
  have e : ∀ v, logRatio a x v = gain (fun _ : Unit => a) c h () x +
      ellN (fun i => -(h * a i / (c i + h * a i) * x i)) (fun i => h * a i ^ 2 / (c i + h * a i)) s v := by
    intro v
    simp only [logRatio, gain, ellN, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (0 : ℝ) < a i := ha i
    have h2 : (0 : ℝ) < c i := hc0 i
    have h4 : (0 : ℝ) < h := hh
    have e1 : (h * a i ^ 2 / c i : ℝ) / (h * a i ^ 2 / (c i + h * a i)) = (c i + h * a i) / c i := by field_simp
    simp only [ell, hs]
    push_cast
    rw [e1]
    generalize Real.log ((c i + h * a i : ℝ) / c i) = l
    field_simp
    ring
  simp_rw [e]
  refine lintegral_exp_add_ellN _ _ (fun i => ?_) (s_pos ha hb hc hh hs)
  have := ha i; have := hc0 i
  positivity

/-- Long shifts are rare, also after a linear tilt. -/
lemma tail_bound {B Y : ℝ} (x : n → ℝ) (hx : relSq a x ≤ Y ^ 2) {G : (n → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ v in {v | relSq a v ≤ B ^ 2}ᶜ, ENNReal.ofReal (Real.exp (-∑ i, x i * v i / a i)) * G v ∂normal s ≤
      ENNReal.ofReal (tail (Fintype.card n) h B Y) *
        ∫⁻ v, G v ∂normalAt (fun i => -(2 * s i * x i / a i)) (fun i => 2 * s i) := by
  have hs0 := s_pos ha hb hc hh hs
  have h4 : (0 : ℝ) < h := hh
  rw [← lintegral_exp_ellN _ (fun i => by have := hs0 i; positivity) hs0 hG, ← lintegral_const_mul _ (by fun_prop)]
  refine (setLIntegral_mono' (measurableSet_le (by fun_prop) measurable_const).compl fun v hv => ?_).trans
    (setLIntegral_le_lintegral _ _)
  rw [tail, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) _
  have hv' : B ^ 2 ≤ relSq a v := (not_le.mp (show ¬ relSq a v ≤ B ^ 2 from hv)).le
  have key : -∑ i, x i * v i / a i + relSq a v / (4 * h) ≤ Fintype.card n / 2 * Real.log 2 + h * relSq a x +
      ellN (fun i => -(2 * s i * x i / a i)) (fun i => 2 * s i) s v := by
    have e0 : (Fintype.card n : ℝ) / 2 * Real.log 2 = ∑ _i : n, Real.log 2 / 2 := by simp; ring
    simp only [e0, relSq, ellN, Finset.sum_div, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : (0 : ℝ) < a i := ha i
    have h2 : (0 : ℝ) < s i := hs0 i
    have h3 : (s i : ℝ) ≤ h * a i := by
      have h5 : (0 : ℝ) < b i := hb i
      rw [hs, ← hc]; push_cast
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_pos (mul_pos h4 h1) h5]
    have e1 : Real.log ((s i : ℝ) / (2 * s i)) = -Real.log 2 := by
      rw [← Real.log_inv]; congr 1; field_simp
    have e2 : -(v i - -(2 * s i * x i / a i)) ^ 2 / (2 * (2 * s i)) + v i ^ 2 / (2 * s i) =
        v i ^ 2 / (4 * s i) - x i * v i / a i - s i * x i ^ 2 / a i ^ 2 := by field_simp; ring
    have g1 : v i ^ 2 / a i / (4 * h) ≤ v i ^ 2 / (4 * s i) := by
      rw [div_div]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
    have g2 : s i * x i ^ 2 / a i ^ 2 ≤ h * (x i ^ 2 / a i) := by
      rw [div_le_iff₀ (by positivity)]
      have : h * (x i ^ 2 / a i) * a i ^ 2 = h * a i * x i ^ 2 := by field_simp
      rw [this]; gcongr
    simp only [ell]
    push_cast
    rw [e1]
    rw [neg_div] at e2
    linarith
  have g3 : B ^ 2 / (4 * h) ≤ relSq a v / (4 * h) := by gcongr
  have g4 : h * relSq a x ≤ h * Y ^ 2 := by gcongr
  rw [neg_div]
  linarith

omit hb hc hh hs in
lemma logRatio_le_linear (x v : n → ℝ) : logRatio a x v ≤ -∑ i, x i * v i / a i := by
  rw [logRatio, neg_le_neg_iff]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : (0 : ℝ) < a i := ha i
  rw [div_le_div_iff₀ h1 (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (v i)) h1.le]

/-- The bound on the logarithm of the ratio of densities, for one block. -/
def blockCap (a b s : n → ℝ≥0) (h : ℝ≥0) (v : n → ℝ) : ℝ :=
  ∑ i, (v i ^ 2 / (2 * s i) + Real.log (1 + h * a i / b i) / 2)

omit ha hb hc hh hs in
@[fun_prop] lemma measurable_blockCap : Measurable (blockCap a b s h) := by unfold blockCap; fun_prop

omit ha hb hc hh hs in
lemma capLog_nonneg (i : n) : 0 ≤ Real.log (1 + h * a i / b i) / 2 :=
  div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) zero_le_two

omit ha hb hc hh hs in
lemma blockCap_nonneg (v : n → ℝ) : 0 ≤ blockCap a b s h v :=
  Finset.sum_nonneg fun i _ => add_nonneg (by positivity) (capLog_nonneg i)

lemma blockCap_short {g B : ℝ} (g0 : 0 ≤ g) (hg : ∀ i, (c i : ℝ) ≤ g * a i) {v : n → ℝ} (hv : relSq a v ≤ B ^ 2) :
    blockCap a b s h v ≤ g * B ^ 2 / (2 * h) + ∑ i, Real.log (1 + h * a i / b i) / 2 := by
  have h4 : (0 : ℝ) < h := hh
  rw [blockCap, Finset.sum_add_distrib, add_le_add_iff_right]
  calc _ ≤ ∑ i, g / (2 * h) * (v i ^ 2 / a i) := Finset.sum_le_sum fun i _ => by
        have h1 : (0 : ℝ) < a i := ha i
        have h2 : (0 : ℝ) < c i := by rw [← hc i]; push_cast; positivity
        have e : v i ^ 2 / (2 * s i) = c i / a i / (2 * h) * (v i ^ 2 / a i) := by rw [hs]; push_cast; field_simp
        rw [e]
        gcongr
        rw [div_le_iff₀ h1]; exact hg i
    _ = g / (2 * h) * relSq a v := by rw [relSq, Finset.mul_sum]
    _ ≤ g / (2 * h) * B ^ 2 := by gcongr
    _ = _ := by ring

lemma lintegral_blockCap {Y k : ℝ} (hk : 0 ≤ k) (x : n → ℝ) (hx : relSq a x ≤ Y ^ 2) :
    ∫⁻ v, ENNReal.ofReal (k + blockCap a b s h v) ∂normalAt (fun i => -(2 * s i * x i / a i)) (fun i => 2 * s i) ≤
      ENNReal.ofReal (k + Fintype.card n + 2 * h * Y ^ 2 + ∑ i, Real.log (1 + h * a i / b i) / 2) := by
  have h4 : (0 : ℝ) < h := hh
  have i0 : ∀ (m : ℝ) (β : ℝ≥0) (i : n), Integrable (fun t : ℝ => t ^ 2 / (2 * s i) + Real.log (1 + h * a i / b i) / 2)
      (gaussianReal m β) := fun m β i => by
    have := integrable_sq_gaussianReal m β 0
    simp only [sub_zero] at this
    exact (this.div_const _).add (integrable_const _)
  have i2 : ∀ i, Integrable (fun v : n → ℝ => v i ^ 2 / (2 * s i) + Real.log (1 + h * a i / b i) / 2)
      (Measure.pi fun i => gaussianReal (-(2 * s i * x i / a i)) (2 * s i)) := fun i =>
    integrable_comp_eval (μ := fun i => gaussianReal (-(2 * s i * x i / a i)) (2 * s i)) (i := i) (i0 _ _ i)
  have i1 : Integrable (blockCap a b s h) (normalAt (fun i => -(2 * s i * x i / a i)) (fun i => 2 * s i)) :=
    integrable_finsetSum _ fun i _ => i2 i
  have i3 : Integrable (fun v => k + blockCap a b s h v)
      (normalAt (fun i => -(2 * s i * x i / a i)) (fun i => 2 * s i)) := (integrable_const k).add i1
  rw [← ofReal_integral_eq_lintegral_ofReal i3
    (ae_of_all _ fun v => add_nonneg hk (blockCap_nonneg v))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_add (integrable_const k) i1]
  unfold blockCap normalAt
  rw [integral_finsetSum _ fun i _ => i2 i]
  have : ∑ i, ∫ v : n → ℝ, v i ^ 2 / (2 * s i) + Real.log (1 + h * a i / b i) / 2
      ∂Measure.pi (fun i => gaussianReal (-(2 * s i * x i / a i)) (2 * s i)) ≤
      ∑ i, (1 + 2 * h * (x i ^ 2 / a i) + Real.log (1 + h * a i / b i) / 2) := Finset.sum_le_sum fun i _ => by
    have h0 := integrable_sq_gaussianReal (-(2 * s i * x i / a i)) (2 * s i) 0
    have h1 := integral_sq_gaussianReal (-(2 * s i * x i / a i)) (2 * s i) 0
    simp only [sub_zero] at h0 h1
    rw [integral_comp_eval (μ := fun i => gaussianReal (-(2 * s i * x i / a i)) (2 * s i)) (i := i)
      (i0 _ _ i).aestronglyMeasurable, integral_add (h0.div_const _) (integrable_const _),
      integral_div, h1]
    have h2 : (0 : ℝ) < s i := s_pos ha hb hc hh hs i
    have h5 : (0 : ℝ) < a i := ha i
    have h3 : (s i : ℝ) ≤ h * a i := by
      have h6 : (0 : ℝ) < b i := hb i
      rw [hs, ← hc]; push_cast
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_pos (mul_pos h4 h5) h6]
    have e : (((2 * s i : ℝ≥0) : ℝ) + (-(2 * s i * x i / a i)) ^ 2) / (2 * s i) = 1 + 2 * (s i / a i) * (x i ^ 2 / a i) := by
      push_cast; field_simp
    rw [e]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    gcongr
    rwa [div_le_iff₀ h5]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at this
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have g4 : 2 * h * relSq a x ≤ 2 * h * Y ^ 2 := by gcongr
  unfold relSq at g4
  linarith

omit ha hh hs in
lemma score_nonneg (x : n → ℝ) : 0 ≤ score (fun _ : Unit => a) (fun _ => b) c h () x := by
  refine Finset.sum_nonneg fun i _ => ?_
  have h1 : (0 : ℝ) < b i := hb i
  have h2 : (0 : ℝ) < c i + h * a i := by rw [← hc i]; push_cast; positivity
  have g := Real.one_sub_inv_le_log_of_pos (div_pos h2 h1)
  rw [inv_div] at g
  have e : (b i : ℝ) / (2 * (c i + h * a i)) = b i / (c i + h * a i) / 2 := by field_simp
  have : (0 : ℝ) ≤ (1 + h) * c i * x i ^ 2 / (2 * (c i + h * a i) ^ 2) := by positivity
  rw [e]; linarith

omit hs hh in
lemma mean_exp_gain (p : Run → ℝ) (hp : ∀ r, 0 ≤ p r) (hp1 : ∑ r, p r = 1) (y : Run → n → ℝ)
    (hm : ∑ i, (a i : ℝ) / (c i + h * a i) ≤ ∑ r, p r * ∑ i, y r i ^ 2 / (c i + h * a i)) :
    Real.exp (-Fintype.card n * h ^ 2 / 2) ≤ ∑ r, p r * Real.exp (gain (fun _ : Unit => a) c h () (y r)) := by
  have h4 : (0 : ℝ) ≤ h := h.2
  set t : ℝ := -Fintype.card n * h ^ 2 / 2 with ht
  set k : ℝ := ∑ i, Real.log ((c i + h * a i) / c i) / 2 with hk
  have eg : ∀ r, gain (fun _ : Unit => a) c h () (y r) = h / 2 * (∑ i, y r i ^ 2 / (c i + h * a i)) - k := fun r => by
    simp only [gain, hk, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (0 : ℝ) < b i := hb i
    have h2 : (0 : ℝ) < c i + h * a i := by rw [← hc i]; push_cast; positivity
    field_simp
  have low : t ≤ h / 2 * (∑ i, (a i : ℝ) / (c i + h * a i)) - k := by
    have e0 : t = ∑ _i : n, -((h : ℝ) ^ 2 / 2) := by simp [ht]; ring
    simp only [e0, hk, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : (0 : ℝ) < b i := hb i
    have h3 : (0 : ℝ) < a i := ha i
    have h5 : (c i : ℝ) = a i + b i := by exact_mod_cast (hc i).symm
    have h2 : (0 : ℝ) < c i := by rw [h5]; positivity
    have g1 := Real.log_le_sub_one_of_pos (div_pos (show (0 : ℝ) < c i + h * a i by positivity) h2)
    have g2 : ((c i : ℝ) + h * a i) / c i - 1 - h * (a i / (c i + h * a i)) = h ^ 2 * (a i / c i) * (a i / (c i + h * a i)) := by
      field_simp; ring
    have g3 : (a i : ℝ) / c i ≤ 1 := by rw [div_le_one h2]; linarith
    have g4 : (a i : ℝ) / (c i + h * a i) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have g5 : (h : ℝ) ^ 2 * (a i / c i) * (a i / (c i + h * a i)) ≤ h ^ 2 * 1 * 1 := by gcongr
    linarith
  calc Real.exp t ≤ ∑ r, p r * (Real.exp t * (gain (fun _ : Unit => a) c h () (y r) - t + 1)) := by
        simp only [mul_left_comm (p _) (Real.exp t), ← Finset.mul_sum, eg, mul_add, mul_sub, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, mul_left_comm (p _) ((h : ℝ) / 2)]
        nlinarith [Real.exp_pos t, mul_le_mul_of_nonneg_left hm (div_nonneg h4 zero_le_two)]
    _ ≤ _ := Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (by
        have := Real.add_one_le_exp (gain (fun _ : Unit => a) c h () (y r) - t)
        rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos t)] at this
        linarith) (hp r)

end LowerBounds.Squares

end
