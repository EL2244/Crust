import LowerBounds.Reject.Gauss.Witness.Moment
/-! # Tests that cut the density

A *cut* at level `g` keeps a state with chance `min 1 (g · ratio)`, so that the density on a pass is the smaller of the
true density and `g` times the key-free one. In the local cut each party cuts alone, and the simulation holds under
free inputs. In the joint cut the test multiplies all parties' ratios first, and the simulation holds under checked
inputs. -/
noncomputable section
namespace LowerBounds.Reject.Gauss
open MeasureTheory ProbabilityTheory Real Set Function Common
open scoped ENNReal NNReal

theorem hell_mul {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) : hell (c * a) (c * b) = c * hell a b := by
  unfold hell; rw [sqrt_mul hc, sqrt_mul hc, ← mul_sub, mul_pow, sq_sqrt hc]

theorem hell_cut {t : ℝ} (ht : 0 ≤ t) {s : ℕ} (hs : 0 < s) : hell (min 1 t) t ≤ t ^ (s + 1) / (exp 1 * s) ^ 2 := by
  rcases le_total t 1 with h | h
  · rw [min_eq_right h, hell, sub_self]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  set a := √t with ha
  have ha1 : 1 ≤ a := one_le_sqrt.2 h
  have ha0 : 0 < a := by linarith
  have h1 : a - 1 ≤ a * log a := by
    have := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos ha0) ha0.le
    rwa [mul_sub, mul_one, mul_inv_cancel₀ ha0.ne'] at this
  have h2 : exp 1 * (s * log a) ≤ a ^ s := by
    have := mul_le_mul_of_nonneg_left (add_one_le_exp (s * log a - 1)) (exp_pos 1).le
    rwa [sub_add_cancel, ← exp_add, add_sub_cancel, exp_nat_mul, exp_log ha0] at this
  have h3 : a - 1 ≤ a ^ (s + 1) / (exp 1 * s) := by
    rw [le_div_iff₀ (by positivity), pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left h2 ha0.le, mul_le_mul_of_nonneg_right h1 (show 0 ≤ exp 1 * s by positivity)]
  rw [min_eq_left h, hell, sqrt_one, ← ha, ← neg_sub, neg_sq, ← sq_sqrt ht, ← ha, ← pow_mul, mul_comm 2, pow_mul,
    ← div_pow]
  exact pow_le_pow_left₀ (sub_nonneg.2 ha1) h3 2

theorem le_cut_add {t : ℝ} (ht : 0 ≤ t) (s : ℕ) : t ≤ min 1 t + t ^ (s + 1) := by
  rcases le_total t 1 with h | h
  · rw [min_eq_right h]; exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_left h]; linarith [(le_self_pow₀ h (by omega) : t ≤ t ^ (s + 1))]

/-- A cut of a ratio of mean 1 and moment at most `μ`: what it keeps, and its error. -/
theorem cut_bounds {X : Type*} [MeasurableSpace X] (P : Measure X) {f : X → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    {g μ : ℝ} {s : ℕ} (hg : 0 ≤ g) (hs : 0 < s) (hμ : 0 ≤ μ) (h1 : ∫⁻ x, ENNReal.ofReal (f x) ∂P = 1)
    (h2 : ∫⁻ x, ENNReal.ofReal (f x ^ (s + 1)) ∂P ≤ ENNReal.ofReal μ) :
    ENNReal.ofReal (g - g ^ (s + 1) * μ) ≤ ∫⁻ x, ENNReal.ofReal (min 1 (g * f x)) ∂P ∧
      ∫⁻ x, ENNReal.ofReal (hell (min 1 (g * f x)) (g * f x)) ∂P ≤
        ENNReal.ofReal (g ^ (s + 1) * μ / (exp 1 * s) ^ 2) := by
  have hp : ∫⁻ x, ENNReal.ofReal ((g * f x) ^ (s + 1)) ∂P ≤ ENNReal.ofReal (g ^ (s + 1) * μ) := by
    simp_rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg hg _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact mul_le_mul_right h2 _
  constructor
  · rw [ENNReal.ofReal_sub _ (by positivity), tsub_le_iff_right]
    calc ENNReal.ofReal g = ∫⁻ x, ENNReal.ofReal (g * f x) ∂P := by
          simp_rw [ENNReal.ofReal_mul hg]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, mul_one]
      _ ≤ ∫⁻ x, ENNReal.ofReal (min 1 (g * f x)) + ENNReal.ofReal ((g * f x) ^ (s + 1)) ∂P :=
          lintegral_mono fun x => (ENNReal.ofReal_le_ofReal (le_cut_add (mul_nonneg hg (h0 x)) s)).trans
            ENNReal.ofReal_add_le
      _ ≤ _ := by rw [lintegral_add_left (by fun_prop)]; exact add_le_add_right hp _
  · refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hell_cut (mul_nonneg hg (h0 x)) hs)).trans ?_
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    simp_rw [ENNReal.ofReal_div_of_pos (show 0 < (exp 1 * s) ^ 2 by positivity), div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by positivity)).ne')]
    exact mul_le_mul_left hp _

variable {T R n : ℕ} {D : Type}

namespace Model
variable (M : Model T R n D)

/-- Each party keeps its state with chance `min 1 (g · ratio)`, and the attempt passes if all do. -/
def IsLocalCut (g : ℝ) : Prop := ∀ d x, M.acc d x = ∏ j, min 1 (g * M.ratio j d (x j))

/-- The attempt passes with chance `min 1 (g · ∏ ratio)`. -/
def IsJointCut (g : ℝ) : Prop := ∀ d x, M.acc d x = min 1 (g * ∏ j, M.ratio j d (x j))

variable {M}

theorem prod_update {X : Type*} (f : Fin T → X → ℝ) (x : Fin T → X) (j : Fin T) (a : X) :
    ∏ i, f i (update x j a i) = (∏ i ∈ Finset.univ.erase j, f i (x i)) * f j a := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), update_self]
  exact congrArg (· * _) (Finset.prod_congr rfl fun i hi => by rw [update_of_ne (Finset.ne_of_mem_erase hi)])

/-- The error at fixed data and fixed states of the others, when the test cuts party `j`'s ratio. -/
theorem error_at (h : M.PiecesOk) (j : Fin T) (d : D) (x : Fin T → State R n) {c g : ℝ} (hc : 0 ≤ c)
    (ha : ∀ a, M.acc d (update x j a) = c * min 1 (g * M.ratio j d a)) :
    ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hell (M.passDensity j d x u z) (c * g * M.pieceDensity j z)) ∂volume ∂M.keyDist j =
      ENNReal.ofReal c * ∫⁻ a, ENNReal.ofReal (hell (min 1 (g * M.ratio j d a)) (g * M.ratio j d a)) ∂M.stateDist j := by
  have hr := M.measurable_ratio j d
  have hm : Measurable fun a => ENNReal.ofReal (hell (min 1 (g * M.ratio j d a)) (g * M.ratio j d a)) :=
    measurable_hell (by fun_prop) (by fun_prop)
  have hb := M.measurable_back d
  rw [M.lintegral_stateDist j d h hm, lintegral_lintegral_swap (μ := volume) (ν := M.keyDist j)
    (f := fun z u => ENNReal.ofReal (M.pieceDensity j (z - M.mul d u)) * ENNReal.ofReal
      (hell (min 1 (g * M.ratio j d (u, z - M.mul d u))) (g * M.ratio j d (u, z - M.mul d u))))
    (((M.measurable_pieceDensity j).comp hb.snd).ennreal_ofReal.mul (hm.comp hb)).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  have hp := M.pieceDensity_nonneg j (z - M.mul d u)
  rw [← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_mul hc, ← mul_assoc, ← hell_mul (mul_nonneg hc hp), passDensity, ha,
    ← M.density_mul_ratio j d h z u]
  congr 2 <;> ring

theorem le_mean {p : PMF D} {c : ℝ≥0∞} {f : D → ℝ≥0∞} (h : ∀ d, c ≤ f d) : c ≤ mean p f := by
  refine le_trans (le_of_eq ?_) (ENNReal.tsum_le_tsum fun d => mul_le_mul_right (h d) _)
  rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

theorem mean_le_mul {p : PMF D} {c : ℝ≥0∞} {f g : D → ℝ≥0∞} (h : ∀ d, f d ≤ c * g d) : mean p f ≤ c * mean p g := by
  rw [mean, mean, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun d => by rw [mul_left_comm]; exact mul_le_mul_right (h d) _

/-- **The local cut** is a test, is key-free under free inputs, and passes often. -/
theorem localCut (h : M.PiecesOk) {g μ ε : ℝ} {s : ℕ} (hg : 0 ≤ g) (hs : 0 < s) (hε : 0 ≤ ε) (hμ0 : 0 ≤ μ)
    (hl : M.IsLocalCut g)
    (hμ : ∀ j d, ∫⁻ x, ENNReal.ofReal (M.ratio j d x ^ (s + 1)) ∂M.stateDist j ≤ ENNReal.ofReal μ)
    (he : g ^ (s + 1) * μ / (exp 1 * s) ^ 2 ≤ ε * (g - g ^ (s + 1) * μ)) :
    M.TestOk ∧ M.KeyFree ε ∧ ENNReal.ofReal (g - g ^ (s + 1) * μ) ^ T ≤ M.passHonest := by
  have hr := M.measurable_ratio
  have l0 : ∀ j d a, 0 ≤ min 1 (g * M.ratio j d a) := fun j d a =>
    le_min zero_le_one (mul_nonneg hg (M.ratio_nonneg j d a))
  have lm : ∀ j d, Measurable fun a => min 1 (g * M.ratio j d a) := fun j d =>
    measurable_const.min ((hr j d).const_mul g)
  have ht : M.TestOk := fun d => by
    rw [show M.acc d = fun x => ∏ j, min 1 (g * M.ratio j d (x j)) from funext (hl d)]
    exact ⟨Finset.measurable_prod _ fun j _ => (lm j d).comp (measurable_pi_apply j), fun x =>
      ⟨Finset.prod_nonneg fun j _ => l0 j d _, Finset.prod_le_one₀ (fun j _ => l0 j d _) fun j _ => min_le_left _ _⟩⟩
  have cut := fun j d => cut_bounds (M.stateDist j) (hr j d) (M.ratio_nonneg j d) hg hs hμ0 (M.ratio_mean j d h)
    (hμ j d)
  refine ⟨ht, fun j B hB hj => ?_, le_mean fun d => ?_⟩
  · let c : D → (Fin T → State R n) → ℝ := fun d x => ∏ i ∈ Finset.univ.erase j, min 1 (g * M.ratio i d (x i))
    have c0 : ∀ d x, 0 ≤ c d x := fun d x => Finset.prod_nonneg fun i _ => l0 i d _
    have cm : ∀ d, Measurable (c d) := fun d => Finset.measurable_prod _ fun i _ => (lm i d).comp (measurable_pi_apply i)
    have ha : ∀ d x a, M.acc d (update x j a) = c d x * min 1 (g * M.ratio j d a) := fun d x a => by
      rw [hl]; exact prod_update (fun i a => min 1 (g * M.ratio i d a)) x j a
    refine ⟨fun d p => c d p.1 * g * M.pieceDensity j p.2, fun d => (((cm d).comp measurable_fst).mul_const g).mul
      ((M.measurable_pieceDensity j).comp measurable_snd), le_trans (mean_le_mul fun d => ?_)
        (mul_le_mul_right (le_max_right _ _) _)⟩
    have e := pass_update j d ht hB (M.allowed_honest j)
    rw [← hj, update_eq_self, hj] at e
    simp only [honest, cond_univ, given, ha, ENNReal.ofReal_mul (c0 d _)] at e
    simp_rw [lintegral_mul_const _ (cm d).ennreal_ofReal] at e
    rw [e, lintegral_const_mul _ (lm j d).ennreal_ofReal]
    simp_rw [fun x => error_at h j d x (c0 d x) (ha d x)]
    rw [lintegral_mul_const _ (cm d).ennreal_ofReal, mul_left_comm]
    refine mul_le_mul_right ((cut j d).2.trans ((ENNReal.ofReal_le_ofReal he).trans ?_)) _
    rw [ENNReal.ofReal_mul hε]; exact mul_le_mul_right (cut j d).1 _
  · simp_rw [playDist_honest, hl d, ENNReal.ofReal_prod_of_nonneg fun j _ => l0 j d _]
    rw [lintegral_pi_prod M.stateDist fun j => (lm j d).ennreal_ofReal]
    simpa using Finset.prod_le_prod' (s := Finset.univ) fun j _ => (cut j d).1

/-- **The joint cut** is a test, is key-free under checked inputs, and passes more often. -/
theorem jointCut (h : M.PiecesOk) {g μ ε : ℝ} {s : ℕ} (hg : 0 ≤ g) (hs : 0 < s) (hε : 0 ≤ ε) (hμ0 : 0 ≤ μ)
    (hl : M.IsJointCut g)
    (hμ : ∀ j d, ∫⁻ x, ENNReal.ofReal (M.ratio j d x ^ (s + 1)) ∂M.stateDist j ≤ ENNReal.ofReal μ)
    (he : g ^ (s + 1) * μ ^ T / (exp 1 * s) ^ 2 ≤ ε * (g - g ^ (s + 1) * μ ^ T)) :
    M.TestOk ∧ M.KeyFreeChecked ε ∧ ENNReal.ofReal (g - g ^ (s + 1) * μ ^ T) ≤ M.passHonest := by
  have hr := M.measurable_ratio
  have r0 := M.ratio_nonneg
  have pm : ∀ d, Measurable fun x : Fin T → State R n => ∏ j, M.ratio j d (x j) := fun d =>
    Finset.measurable_prod _ fun j _ => (hr j d).comp (measurable_pi_apply j)
  have p0 : ∀ d (x : Fin T → State R n), 0 ≤ ∏ j, M.ratio j d (x j) := fun d x => Finset.prod_nonneg fun j _ => r0 j d _
  have ht : M.TestOk := fun d => by
    rw [show M.acc d = fun x => min 1 (g * ∏ j, M.ratio j d (x j)) from funext (hl d)]
    exact ⟨measurable_const.min ((pm d).const_mul g), fun x =>
      ⟨le_min zero_le_one (mul_nonneg hg (p0 d x)), min_le_left _ _⟩⟩
  have cut := fun d => cut_bounds (Measure.pi M.stateDist) (pm d) (p0 d) (μ := μ ^ T) hg hs (by positivity) (by
      simp_rw [ENNReal.ofReal_prod_of_nonneg fun j _ => r0 j d _]
      rw [lintegral_pi_prod M.stateDist fun j => (hr j d).ennreal_ofReal]
      simp [M.ratio_mean _ d h]) (by
      simp_rw [← Finset.prod_pow, ENNReal.ofReal_prod_of_nonneg fun j _ => pow_nonneg (r0 j d _) _]
      rw [lintegral_pi_prod M.stateDist fun j => ((hr j d).pow_const _).ennreal_ofReal, ENNReal.ofReal_pow hμ0]
      simpa using Finset.prod_le_prod' (s := Finset.univ) fun j _ => hμ j d)
  refine ⟨ht, fun j => ?_, le_mean fun d => by simpa only [playDist_honest, hl d] using (cut d).1⟩
  let c : D → (Fin T → State R n) → ℝ := fun d x => g * ∏ i ∈ Finset.univ.erase j, M.ratio i d (x i)
  have cm : ∀ d, Measurable (c d) := fun d =>
    (Finset.measurable_prod _ fun i _ => (hr i d).comp (measurable_pi_apply i)).const_mul g
  have hu : ∀ d x a, g * ∏ i, M.ratio i d (update x j a i) = c d x * M.ratio j d a := fun d x a => by
    rw [prod_update (fun i a => M.ratio i d a) x j a, ← mul_assoc]
  refine ⟨fun d p => 1 * c d p.1 * M.pieceDensity j p.2, fun d => (((cm d).comp measurable_fst).const_mul 1).mul
    ((M.measurable_pieceDensity j).comp measurable_snd), mean_le_mul fun d => ?_⟩
  have hm : Measurable fun x : Fin T → State R n =>
      ENNReal.ofReal (hell (min 1 (g * ∏ j, M.ratio j d (x j))) (g * ∏ j, M.ratio j d (x j))) :=
    measurable_hell (measurable_const.min ((pm d).const_mul g)) ((pm d).const_mul g)
  have e := lintegral_update M.stateDist j (M.stateDist j) hm
  rw [update_eq_self] at e
  replace e := e.trans (lintegral_lintegral_swap (f := fun x a => ENNReal.ofReal
    (hell (min 1 (g * ∏ i, M.ratio i d (update x j a i))) (g * ∏ i, M.ratio i d (update x j a i))))
    (hm.comp measurable_update').aemeasurable).symm
  simp only
  simp_rw [fun x => error_at h j d x zero_le_one (g := c d x) fun a => by rw [hl, hu, one_mul], playDist_honest, hl d,
    ENNReal.ofReal_one, one_mul, ← hu]
  refine e.symm.trans_le ((cut d).2.trans ((ENNReal.ofReal_le_ofReal he).trans ?_))
  rw [ENNReal.ofReal_mul hε]; exact mul_le_mul_right (cut d).1 _

end Model
end LowerBounds.Reject.Gauss
