import Ml87.Glaze.Groups.Proof.Ripple.Sum
import Ml87.Glaze.Groups.Proof.Ripple.Wave
import Ml87.Glaze.Groups.Proof.Ripple.Masses
-- A copy of `Ml87.Glaze.Joined.Proof.Ripple.Extra` for keys on small groups.
/-! # No shell is much likelier given the opened sum -/
noncomputable section
namespace Glaze.Game.Joined.Rip
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real Glaze.Game.Prem
open Finset hiding image
open scoped ENNReal Matrix
variable {L : Line}

/-- The uncut score is a score under the weight `e^θ`. -/
theorem exists_untilted (t0 : 0 ≤ L.t) : ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ freeMass L (chiLaw 257) = untilted ν := by
  have p : 0 < 1 + L.t := by linarith
  have r0 := sqrt_pos.2 p
  haveI := chiLaw_prob (n := 257) (by norm_num)
  haveI := sphereLaw_prob (n := 257) (by norm_num)
  let θ (g : Vec 257) : ℝ := L.Ct - L.B * g 0 - L.t * ‖g‖ ^ 2 / 2
  have mθ : Measurable θ := by fun_prop
  have mw : Measurable fun g => ENNReal.ofReal (exp (θ g)) := by fun_prop
  have one := lintegral_widened t0 (EuclideanSpace.single 0 (L.B / √(1 + L.t))) (G := fun _ => 1) measurable_const
  have e (g : Vec 257) : -Inner.inner ℝ (EuclideanSpace.single 0 (L.B / √(1 + L.t)) : Vec 257) (√(1 + L.t) • g) -
      ‖(EuclideanSpace.single 0 (L.B / √(1 + L.t)) : Vec 257)‖ ^ 2 / 2 - L.t * ‖g‖ ^ 2 / 2 + 257 / 2 * log (1 + L.t) = θ g := by
    rw [EuclideanSpace.inner_single_left, EuclideanSpace.norm_single, Real.norm_eq_abs, sq_abs, div_pow, sq_sqrt p.le]
    simp only [θ, Line.Ct, conj_trivial, PiLp.smul_apply, smul_eq_mul]
    field_simp; ring
  simp only [e, mul_one, lintegral_const, measure_univ] at one
  refine ⟨((stdGaussian (Vec 257)).withDensity fun g => .ofReal (exp (θ g))).map θ, ⟨?_⟩, funext fun n => ?_⟩
  · rw [Measure.map_apply mθ .univ, Set.preimage_univ, withDensity_apply _ .univ, Measure.restrict_univ, one]
  · have m : Measurable fun x : ℝ => ENNReal.ofReal (exp (-x)) * dithered x n := Measurable.mul (by fun_prop) (measurable_dithered n)
    rw [untilted, lintegral_map m mθ, lintegral_withDensity_eq_lintegral_mul _ mw (g := fun g => ENNReal.ofReal (exp (-θ g)) * dithered (θ g) n) (m.comp mθ)]
    have k (g : Vec 257) : ((fun g => ENNReal.ofReal (exp (θ g))) * fun g => ENNReal.ofReal (exp (-θ g)) * dithered (θ g) n) g = dithered (θ g) n := by
      rw [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, add_neg_cancel, exp_zero, ENNReal.ofReal_one, one_mul]
    rw [lintegral_congr k, ← spherical_chi, lintegral_spherical _ (G := fun g => dithered (θ g) n) ((measurable_dithered n).comp mθ), freeMass,
      lintegral_prod _ (measurable_free L n).aemeasurable]
    refine lintegral_congr fun r => lintegral_congr_ae (ae_norm_sphere.mono fun u hu => congrArg (dithered · n) ?_)
    simp only [θ, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, PiLp.smul_apply, smul_eq_mul]; ring
/-- A normal score is one too. -/
theorem gaussian_untilted (m : ℝ) {V : ℝ} (hV : 0 < V) (n : ℤ) :
    ∫⁻ θ, dithered θ n ∂gaussianReal m V.toNNReal = .ofReal (exp (m + V / 2)) * untilted (gaussianReal (m + V) V.toNNReal) n := by
  have m' : Measurable fun x : ℝ => ENNReal.ofReal (exp (-x)) * dithered x n := Measurable.mul (by fun_prop) (measurable_dithered n)
  rw [untilted, gaussianReal_of_var_ne_zero _ (by simpa using hV), gaussianReal_of_var_ne_zero _ (by simpa using hV),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF ..) (measurable_dithered n),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF ..) m', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply, gaussianPDF, ← mul_assoc]
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (mul_nonneg (exp_pos _).le (gaussianPDFReal_nonneg ..)), gaussianPDFReal, gaussianPDFReal,
    Real.coe_toNNReal _ hV.le, mul_left_comm (exp _), ← exp_add, mul_assoc (√_)⁻¹, ← exp_add]
  congr 4; field_simp; ring
/-- The mass of a score at the radius `r`. -/
def atRadius (L : Line) (r : ℝ) (n : ℤ) : ℝ≥0∞ := ∫⁻ u, dithered (L.Ct - r * L.B * u 0 - L.t * r ^ 2 / 2) n ∂sphereLaw 257
theorem measurable_atRadius (L : Line) (n : ℤ) : Measurable fun r => atRadius L r n := by
  have := sphereLaw_prob (n := 257) (by norm_num)
  exact (measurable_free L n).lintegral_prod_right'
theorem freeMass_eq (L : Line) (ν : Measure ℝ) (n : ℤ) : freeMass L ν n = ∫⁻ r, atRadius L r n ∂ν := by
  have := sphereLaw_prob (n := 257) (by norm_num)
  exact lintegral_prod _ (measurable_free L n).aemeasurable
theorem atRadius_le (L : Line) (r : ℝ) (n : ℤ) :
    atRadius L r n ≤ .ofReal 1.36 * ∫⁻ θ, dithered θ n ∂gaussianReal (L.Ct - L.t * r ^ 2 / 2) ((r * L.B) ^ 2 / 254).toNNReal := by
  have e : gaussianReal (L.Ct - L.t * r ^ 2 / 2) ((r * L.B) ^ 2 / 254).toNNReal =
      ((gaussianReal 0 (1 / 254 : ℝ).toNNReal).map (-(r * L.B) * ·)).map (· + (L.Ct - L.t * r ^ 2 / 2)) := by
    rw [gaussianReal_map_const_mul, gaussianReal_map_add_const, mul_zero, zero_add]
    congr 1
    ext
    rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_mul, Real.coe_toNNReal _ (by norm_num), NNReal.coe_mk]; ring
  have m := measurable_dithered n
  rw [e, Measure.map_map (by fun_prop) (by fun_prop), lintegral_map m (by fun_prop)]
  refine (Extra.sphere_le (ψ := fun t => dithered (L.Ct - r * L.B * t - L.t * r ^ 2 / 2) n) (m.comp (by fun_prop))).trans_eq ?_
  congr 1
  exact lintegral_congr fun t => congrArg (dithered · n) (by simp only [Function.comp]; ring)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- The bound at one radius. -/
theorem terms_atRadius (hL : L ∈ lines) (h : Fintype.card ι ≤ 128) {r : ℝ} (hr : 8 ≤ r ∧ r ≤ 25) (i : ι) (v : ℤ) :
    terms L Set.univ (sumMass (Function.update (fun _ : ι => freeMass L (chiLaw 257)) i (atRadius L r))) v ≤ .ofReal (2.45 * (unit * exp (-(v * unit)))) := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨hu, hu'⟩ := Grid.unit_mem
  obtain ⟨t0, t1⟩ := (lineFacts hL).t
  obtain ⟨b0, b1⟩ := (lineFacts hL).B
  have a0 : 0.2 ≤ r * L.B := by nlinarith
  have a1 : r * L.B ≤ 3.75 := by nlinarith
  set V : ℝ := (r * L.B) ^ 2 / 254 with hV
  have V0 : 0.00015 ≤ V := by rw [hV]; nlinarith
  have V1 : V ≤ 0.056 := by rw [hV]; nlinarith
  set m : ℝ := L.Ct - L.t * r ^ 2 / 2 with hm
  obtain ⟨ν₀, p₀, e₀⟩ := exists_untilted (L := L) (by linarith)
  let ν : ι → Measure ℝ := Function.update (fun _ => ν₀) i (gaussianReal (m + V) V.toNNReal)
  haveI : ∀ j, IsProbabilityMeasure (ν j) := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simp only [ν, Function.update_self]; infer_instance
    · simp only [ν, Function.update_of_ne hj]; exact p₀
  obtain ⟨e, e1, he, w, -⟩ := comb_laws L ν v
  have up := terms_le (L := L) (I := Set.univ) (sumMass_le (c := Function.update 1 i (.ofReal (1.36 * exp (m + V / 2))))
    (f := Function.update (fun _ : ι => freeMass L (chiLaw 257)) i (atRadius L r)) (g := fun j => untilted (ν j)) fun j n => by
      rcases eq_or_ne j i with rfl | hj
      · simp only [ν, Function.update_self]
        rw [ENNReal.ofReal_mul (by norm_num), mul_assoc, ← gaussian_untilted m (by linarith)]
        exact atRadius_le L r n
      · simp only [ν, Function.update_of_ne hj, Pi.one_apply, one_mul, e₀, le_refl]) v
  rw [prod_update_of_mem (mem_univ i)] at up
  simp only [Pi.one_apply, prod_const_one, mul_one] at up
  have f := Extra.factor_le h
  rw [one_mul, ← pow_mul] at f
  refine up.trans ((mul_le_mul_right (w.trans (mul_le_mul_left f _)) _).trans ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨l0, l1⟩ := lev_mem L
  have e2 : |e| ≤ 1 / 100 := by
    refine he.trans (le_trans (mul_le_mul_of_nonneg_left ?_ zero_le_two) (wide_ripple (lineFacts hL).comb V0))
    have rV : r2 ≤ V := le_trans (by unfold r2; norm_num) V0
    have top : Summable fun k : ℕ => coef L (k + 1) * exp (-freq (k + 1) ^ 2 * V / 2) :=
      dither_sum.1.of_nonneg_of_le (fun k => by have := (coef_mem L (k + 1)).1; positivity) fun k =>
        (mul_le_of_le_one_left (exp_pos _).le (coef_mem L _).2).trans (exp_le_exp.2 (by nlinarith [sq_nonneg (freq (k + 1))]))
    have le (k : ℕ) : coef L (k + 1) * exp (-freq (k + 1) ^ 2 * r2 / 2) * ∏ j, ‖charFun (ν j) (freq (k + 1))‖ ≤ coef L (k + 1) * exp (-freq (k + 1) ^ 2 * V / 2) := by
      have c0 := (coef_mem L (k + 1)).1
      have a : exp (-freq (k + 1) ^ 2 * r2 / 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg (freq (k + 1)), Grid.r2_pos])
      have b : ∏ j, ‖charFun (ν j) (freq (k + 1))‖ ≤ exp (-freq (k + 1) ^ 2 * V / 2) := by
        rw [← mul_prod_erase univ _ (mem_univ i)]
        refine (mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => norm_charFun_le_one _)).trans (le_of_eq ?_)
        simp only [ν, Function.update_self]
        rw [charFun_gaussianReal, Complex.norm_exp, Real.coe_toNNReal _ (by linarith)]
        congr 1
        simp [← Complex.ofReal_pow]; ring
      exact mul_le_mul (mul_le_of_le_one_right c0 a) b (prod_nonneg fun _ _ => norm_nonneg _) c0
    exact (top.of_nonneg_of_le (fun k => by have := (coef_mem L (k + 1)).1; positivity) le).tsum_le_tsum le top
  have x0 : exp (m + V / 2) ≤ 1.25 := by
    have lg : log (1 + L.t) ≤ L.t := by linarith [log_le_sub_one_of_pos (show 0 < 1 + L.t by linarith)]
    have q : 0 ≤ L.B ^ 2 / (2 * (1 + L.t)) := by positivity
    have q' : 0 ≤ L.t * r ^ 2 := by positivity
    exact (exp_le_exp.2 (show _ ≤ 0.2 by rw [hm, Line.Ct]; linarith)).trans ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))
  have x1 : exp (Fintype.card ι * unit ^ 2 / 24) ≤ 1.02 := by
    have c1 : (Fintype.card ι : ℝ) ≤ 128 := by exact_mod_cast h
    have u2 : unit ^ 2 ≤ 1 / 1000 := (pow_le_pow_left₀ hu.le hu' 2).trans (by norm_num)
    have : (Fintype.card ι : ℝ) * unit ^ 2 ≤ 128 * (1 / 1000) := mul_le_mul c1 u2 (by positivity) (by norm_num)
    exact (exp_le_exp.2 (show _ ≤ 0.01 by linarith)).trans ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))
  rw [sub_eq_add_neg, exp_add (_ / 24)]
  have p := mul_pos hu (exp_pos (-(v * unit)))
  have q : exp (m + V / 2) * (lev L * exp (Fintype.card ι * unit ^ 2 / 24) * (1 + e)) ≤ 1.25 * (1.0001 * 1.02 * (1 + 1 / 100)) :=
    mul_le_mul x0 (mul_le_mul (mul_le_mul l1 x1 (exp_pos _).le (by norm_num)) (by linarith [le_abs_self e]) (by linarith) (by norm_num))
      (mul_nonneg (mul_nonneg (by linarith) (exp_pos _).le) (by linarith)) (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left q p.le]

/-- With one radius on the excess of the outer shells and the others uncut, the sum with `E_∞` has at most `2.45 · 2⁻⁷⁷` times the exponential masses. -/
theorem extra_terms {L : Line} (hL : L ∈ lines) {ι : Type} [Fintype ι] [DecidableEq ι] (h : Fintype.card ι ≤ 128) (i : ι) (v : ℤ) :
    terms L Set.univ (sumMass (Function.update (fun _ : ι => freeMass L (chiLaw 257)) i (freeMass L extra))) v ≤
      .ofReal (2.45 * 2⁻¹ ^ 77 * (unit * exp (-(v * unit)))) := by
  have m (n : ℤ) : Measurable fun r => sumMass (Function.update (fun _ : ι => freeMass L (chiLaw 257)) i (atRadius L r)) n := by
    simp only [Extra.sumMass_update]
    exact Measurable.ennreal_tsum fun k => (measurable_atRadius L _).const_mul _
  have e : sumMass (Function.update (fun _ : ι => freeMass L (chiLaw 257)) i (freeMass L extra)) =
      fun n => ∫⁻ r, sumMass (Function.update (fun _ : ι => freeMass L (chiLaw 257)) i (atRadius L r)) n ∂extra := funext fun n => by
    simp only [Extra.sumMass_update, freeMass_eq L extra]
    rw [lintegral_tsum fun k => ((measurable_atRadius L _).const_mul _).aemeasurable]
    simp only [lintegral_const_mul _ (measurable_atRadius L _)]
  rw [e, terms_lintegral L _ _ m]
  refine (lintegral_mono_ae (Extra.extra_mem.mono fun r hr => terms_atRadius hL h hr i v)).trans_eq ?_
  rw [lintegral_const, extra_univ, mul_right_comm, ENNReal.ofReal_mul' (q := 2⁻¹ ^ 77) (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

end Glaze.Game.Joined.Rip
