import Ml87.Glaze.Game.Statement.UniformReals
import Ml87.Glaze.Game.Proof.UniformRealsCube
import Ml87.Glaze.Game.Proof.ContinuousRound
import Mathlib.Probability.Distributions.Gaussian.CharFun
-- A copy of `Glaze.Game.Proof.UniformReals` at the constants of ML-DSA-87.
/-! # Errors on both sides, beside uniform reals on the other side -/
noncomputable section
namespace Glaze.Game.UniformReals
open Common hiding Vec
open Classical Common.Gauss Common.Gauss.OneHint JointTest MeasureTheory ProbabilityTheory Real NormalForm
open Finset hiding image
open scoped ENNReal
variable {n : ℕ}

/-- The chance that a program accepts. -/
def chance (p : P Prop) : ℝ≥0∞ := law p (fun _ => none) True
theorem pr_chance (p : P Prop) : Pr p = (chance p).toReal := (rfl)
theorem chance_sample {α : Type} (p : PMF α) (k : α → P Prop) : chance (sample p >>= k) = mean p fun a => chance (k a) := (rfl)
theorem chance_le (p : P Prop) : chance p ≤ 1 := PMF.coe_le_one ..
theorem chance_pure (X : Prop) : chance (pure X) = ind X := by
  show (PMF.pure X : PMF Prop) True = _
  by_cases h : X <;> simp [ind, h]
instance : IsProbabilityMeasure (volume[|Set.Ico (0 : ℝ) q]) := cond_isProbabilityMeasure_of_finite (by simp [q]) (by simp)
instance : IsProbabilityMeasure (evenly n) := by unfold evenly; infer_instance
instance (a : ℝ) : IsProbabilityMeasure (Common.normal n a) := by unfold Common.normal; infer_instance

/-! ## Uniform reals are uniform integers plus uniform fractions -/
section Means
variable {β X : Type} [MeasurableSpace X] (p : PMF β) {F : X → β → ℝ≥0∞}
theorem mean_support (g : β → ℝ≥0∞) : mean p g = ∑' b : p.support, p b * g b :=
  (tsum_subtype_eq_of_support_subset (f := fun b => p b * g b) fun _ h => left_ne_zero_of_mul h).symm
theorem measurable_mean (h : ∀ b, Measurable (F · b)) : Measurable fun x => mean p (F x) := by
  have := p.support_countable.to_subtype
  simp only [mean_support]; exact Measurable.tsum fun b => (h b).const_mul _
theorem lintegral_mean_comm (μ : Measure X) (h : ∀ b, Measurable (F · b)) :
    ∫⁻ x, mean p (F x) ∂μ = mean p fun b => ∫⁻ x, F x b ∂μ := by
  have := p.support_countable.to_subtype
  simp only [mean_support]
  rw [lintegral_tsum fun b : p.support => ((h b).const_mul _).aemeasurable]
  exact tsum_congr fun b => lintegral_const_mul _ (h b)
end Means

theorem fract_shift {m : ℕ} [NeZero m] (c : ZMod m) (r : ℤ) (e : ℝ) :
    Int.fract (((c + r).val + (e - r)) / m) = Int.fract ((c.val + e) / m) := by
  obtain ⟨z, hz⟩ : (m : ℤ) ∣ ((c + r).val : ℤ) - r - c.val := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simp)
  refine Int.fract_eq_fract.2 ⟨z, ?_⟩
  have hz := congrArg (Int.cast (R := ℝ)) hz
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] at hz
  rw [← sub_div, div_eq_iff (NeZero.ne _)]
  linarith
theorem noisy_round (c : Common.Vec n Fq) (e : Common.Vec n ℝ) :
    noisy (c + modq fun i => round (e i)) (fun i => e i - round (e i)) = noisy c e :=
  funext fun i => by simp only [noisy, Pi.add_apply, modq, fract_shift]
theorem lintegral_steps {H : ℝ → ℝ≥0∞} (m : Measurable H) (a : ℝ) (k : ℕ) :
    ∑ c ∈ range k, ∫⁻ f in Set.Ico a (a + 1), H (c + f) = ∫⁻ x in Set.Ico a (a + k), H x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := (measurePreserving_add_left volume (k : ℝ)).setLIntegral_comp_preimage (s := Set.Ico (a + k) (a + (k + 1 : ℕ)))
      measurableSet_Ico m
    rw [Set.preimage_const_add_Ico, add_sub_cancel_right, show a + (k + 1 : ℕ) - k = a + 1 by push_cast; ring] at this
    rw [sum_range_succ, ih, this, ← lintegral_union measurableSet_Ico Set.Ico_disjoint_Ico_same,
      Set.Ico_union_Ico_eq_Ico (by simp) (by push_cast; linarith)]
theorem evenly_one {h : ℝ → ℝ≥0∞} (m : Measurable h) :
    ∑ c : Fq, ∫⁻ f in Set.Ico (-1 / 2 : ℝ) (1 / 2), h (q * Int.fract ((c.val + f) / q)) = ∫⁻ x in Set.Ico (0 : ℝ) q, h x := by
  have hq : (0 : ℝ) < q := by norm_num [q]
  have : VAddInvariantMeasure (AddSubgroup.zmultiples (q : ℝ)) ℝ volume := ⟨fun c s _ => measure_preimage_add _ _ _⟩
  have mH : Measurable fun x : ℝ => h (q * Int.fract (x / q)) := m.comp ((measurable_fract.comp (measurable_id.div_const _)).const_mul _)
  have per := (isAddFundamentalDomain_Ioc hq (-1 / 2) volume).setLIntegral_eq (isAddFundamentalDomain_Ioc hq 0 volume)
    (fun x => h (q * Int.fract (x / q))) fun ⟨_, k, e⟩ y => by
      subst e
      simp only [AddSubgroup.mk_vadd, vadd_eq_add, zsmul_eq_mul]
      rw [add_div, mul_div_cancel_right₀ _ hq.ne', Int.fract_intCast_add]
  have steps := lintegral_steps mH (-1 / 2) q
  rw [show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num] at steps
  rw [sum_nbij' (t := range q) (g := fun c => ∫⁻ f in Set.Ico (-1 / 2 : ℝ) (1 / 2), h (q * Int.fract ((c + f) / q))) (·.val) (↑)
    (fun c _ => mem_range.2 c.val_lt) (fun _ _ => mem_univ _) (fun c _ => ZMod.natCast_zmod_val c)
    (fun c hc => ZMod.val_cast_of_lt (mem_range.1 hc)) fun _ _ => rfl, steps, Measure.restrict_congr_set Ico_ae_eq_Ioc, per, zero_add,
    ← Measure.restrict_congr_set Ico_ae_eq_Ioc]
  refine setLIntegral_congr_fun measurableSet_Ico fun x hx => ?_
  rw [Int.fract_eq_self.2 ⟨div_nonneg hx.1 hq.le, (div_lt_one hq).2 hx.2⟩, mul_div_cancel₀ _ hq.ne']
theorem lintegral_evenly {G : Common.Vec n ℝ → ℝ≥0∞} (m : Measurable G) :
    ∫⁻ y, G y ∂evenly n = ∫⁻ f, mean (Common.unif (Common.Vec n Fq)) (fun b => G (noisy b f)) ∂Measure.pi fun _ => cell := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ico (-1 / 2 : ℝ) (1 / 2))) := ⟨by simp; norm_num⟩
  have e : evenly n = ∑ b : Common.Vec n Fq, ((q : ℝ≥0∞)⁻¹ ^ (n * 256)) • (Measure.pi fun _ => cell).map (noisy b) := Measure.pi_eq fun s hs => by
    have one (i) : volume[|Set.Ico (0 : ℝ) q] (s i) = (q : ℝ≥0∞)⁻¹ * ∑ c : Fq,
        volume.restrict (Set.Ico (-1 / 2 : ℝ) (1 / 2)) ((fun f => q * Int.fract ((c.val + f) / q)) ⁻¹' s i) := by
      have := evenly_one (measurable_one.indicator (hs i))
      rw [lintegral_indicator_one (hs i)] at this
      rw [ProbabilityTheory.cond, Measure.smul_apply, ← this, Real.volume_Ico, sub_zero, ENNReal.ofReal_natCast, smul_eq_mul]
      exact congrArg _ (sum_congr rfl fun c _ => lintegral_indicator_one
        (((measurable_fract.comp ((measurable_const_add _).div_const _)).const_mul _) (hs i)))
    simp only [one, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_univ_sum, Fintype.piFinset_univ, mul_sum,
      Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun b _ => congrArg _ ?_
    rw [Measure.map_apply (measurable_noisy b) (.univ_pi hs), cell, ← Measure.pi_pi]
    exact congrArg _ (by ext f; simp [noisy])
  rw [lintegral_mean_comm _ _ fun b => m.fun_comp (measurable_noisy b), e, lintegral_finsetSum_measure, mean, tsum_fintype]
  refine sum_congr rfl fun b _ => ?_
  rw [lintegral_smul_measure, lintegral_map m (measurable_noisy b), smul_eq_mul, unif_apply, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Nat.cast_pow, ENNReal.inv_pow]


/-! ## The distance -/
theorem near_widths {V : Type} [Inhabited V] [Countable V] {read : RealPair → PMF V} (D : Square × Mat → V → P Prop)
    (m : ∀ v, Measurable (read · v)) {s : ℝ × ℝ} (h₁ : 0 < s.1) (h₂ : 0 < s.2) :
    |continuousMlwe s read D - againstReals s read D| ≤ √((1 + delta s.1 ^ 2) ^ 1792 * (1 + delta s.2 ^ 2) ^ 2048 - 1) / 2 := by
  let G (M : Square × Mat) (y : RealPair) := mean (read y) fun v => chance (D M v)
  have mG (M) : Measurable (G M) := Proof.measurable_mean m fun _ => measurable_const
  have mN (b : Common.Vec 7 Fq × Common.Vec 8 Fq) : Measurable fun e : RealPair => (noisy b.1 e.1, noisy b.2 e.2) :=
    ((measurable_noisy _).comp measurable_fst).prodMk ((measurable_noisy _).comp measurable_snd)
  let H (f : RealPair) := mean (Common.unif (Square × Mat)) fun M => mean (Common.unif (Common.Vec 7 Fq × Common.Vec 8 Fq)) fun b =>
    G M (noisy b.1 f.1, noisy b.2 f.2)
  have mB (M) : Measurable fun f : RealPair => mean (Common.unif (Common.Vec 7 Fq × Common.Vec 8 Fq)) fun b =>
    G M (noisy b.1 f.1, noisy b.2 f.2) := measurable_mean _ fun b => (mG M).comp (mN b)
  have shift (e : RealPair) : H (frac e.1, frac e.2) = H e := mean_congr _ fun M _ =>
    (mean_unif_equiv (.addRight (modq fun i => round (e.1 i), modq fun i => round (e.2 i))) _).symm.trans
      (mean_congr _ fun b _ => congrArg (G M) (Prod.ext (noisy_round b.1 e.1) (noisy_round b.2 e.2)))
  have bound := frac_near₂ h₁ h₂ (H := H) (measurable_mean _ mB) fun _ =>
    mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => chance_le _
  rw [continuousMlwe, againstReals, sub_sub_sub_cancel_left, abs_sub_comm]
  refine le_of_eq_of_le (congrArg (|·|) (congrArg₂ (·.toReal - ·.toReal) ((chance_sample ..).trans ?_) ((chance_sample ..).trans ?_))) bound
  · simp only [shift]
    refine Eq.trans (congrArg _ (funext fun M => ?_)) (lintegral_mean_comm _ _ mB).symm
    refine (chance_sample ..).trans (Eq.trans (congrArg _ (funext fun b => ?_)) (lintegral_mean_comm _ _ fun b => (mG M).comp (mN b)).symm)
    exact (chance_sample ..).trans (Proof.mean_mix _ (fun v => (m v).comp (mN b)) _)
  · refine Eq.trans (congrArg _ (funext fun M => ?_)) (lintegral_mean_comm _ _ mB).symm
    refine (chance_sample ..).trans ((Proof.mean_mix _ m _).trans ((lintegral_prod _ (mG M).aemeasurable).trans ?_))
    refine (lintegral_evenly (mG M).lintegral_prod_right').trans (Eq.trans (lintegral_congr fun f => ?_)
      (lintegral_prod _ (mB M).aemeasurable).symm)
    refine Eq.trans ?_ (lintegral_congr fun g => (mean_unif_prod _).symm)
    refine Eq.trans (congrArg _ (funext fun b => lintegral_evenly ((mG M).comp measurable_prodMk_left))) (lintegral_mean_comm _ _
      fun b => measurable_mean _ fun c => (mG M).fun_comp ((mN (b, c)).fun_comp measurable_prodMk_left)).symm
theorem grid_eq (ρ : Row) : (ρ.grid.1 : ℝ) = 0.9995 ∧ (ρ.grid.2 : ℝ) = if ρ.width.2 = 1 then 0.9995 else 0.6622 := by
  unfold Row.grid; split_ifs <;> norm_num
theorem delta_at {σ k e : ℝ} (n : ℕ) (h8 : 8 ≤ 2 * 9.8696 * (σ ^ 2 - 2⁻¹ ^ 10)) (hk : (k + 1) * 0.6931471808 + 1 / 1000 ≤ 2 * 9.8696 * (σ ^ 2 - 2⁻¹ ^ 10))
    (k0 : 0 ≤ k) (kn : k * 20 = n) (e0 : 0 ≤ e) (he : (2 ^ n)⁻¹ ≤ e ^ 20) : delta √(σ ^ 2 - 2⁻¹ ^ 10) ≤ e := by
  have p := pi_sq_gt; have l := log_two_lt_d9
  have v : 0 < σ ^ 2 - 2⁻¹ ^ 10 := by linarith
  refine (delta_le_rpow (k := k) (sqrt_pos.2 v) ?_ ?_).trans (le_of_pow_le_pow_left₀ (n := 20) (by norm_num) e0 ?_)
  · rw [sq_sqrt v.le]; nlinarith
  · rw [sq_sqrt v.le]; nlinarith
  · rwa [← rpow_natCast, ← rpow_mul zero_le_two, neg_mul, Nat.cast_ofNat, kn, rpow_neg zero_le_two, rpow_natCast]
set_option exponentiation.threshold 600 in
theorem near : Near := by
  refine ⟨fun _ => inferInstance, fun V _ _ read D m => ⟨fun s => near_widths D m, fun ρ _ _ => ?_⟩⟩
  intro s
  have wide : delta √(0.9995 ^ 2 - 2⁻¹ ^ 10) ≤ 5.65e-9 :=
    delta_at (k := 27.4) 548 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have narrow : delta √(0.6622 ^ 2 - 2⁻¹ ^ 10) ≤ 3.58e-4 :=
    delta_at (k := 11.45) 229 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have up {d e : ℝ} (k : ℕ) (h0 : 0 ≤ d) (h : d ≤ e) : (1 + d ^ 2) ^ k ≤ exp (k * e ^ 2) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (e ^ 2), pow_le_pow_left₀ h0 h 2]) _
  have join {a b e c : ℝ} (ha : 0 < a) (hb : 0 < b) (d₁ : delta a ≤ 5.65e-9) (d₂ : delta b ≤ e) (c0 : 0 ≤ c)
      (one : (1792 : ℕ) * (5.65e-9 : ℝ) ^ 2 + (2048 : ℕ) * e ^ 2 < 1) (le : 1 / (1 - ((1792 : ℕ) * (5.65e-9 : ℝ) ^ 2 + (2048 : ℕ) * e ^ 2)) ≤ (c * 2) ^ 2 + 1) :
      |continuousMlwe (a, b) read D - againstReals (a, b) read D| ≤ c := by
    refine (near_widths D m ha hb).trans ((div_le_iff₀ two_pos).2 (sqrt_le_iff.2 ⟨by positivity, ?_⟩))
    refine (sub_le_sub_right (mul_le_mul (up 1792 (delta_nonneg _) d₁) (up 2048 (delta_nonneg _) d₂) (by positivity) (by positivity)) 1).trans ?_
    rw [← exp_add, sub_le_iff_le_add]
    exact (exp_bound_div_one_sub_of_interval (by positivity) one).trans le
  simp only [s, narrower, (grid_eq ρ).1, (grid_eq ρ).2]
  split_ifs
  · exact join (sqrt_pos.2 (by norm_num)) (sqrt_pos.2 (by norm_num)) wide wide (by norm_num) (by norm_num) (by norm_num)
  · exact join (sqrt_pos.2 (by norm_num)) (sqrt_pos.2 (by norm_num)) wide narrow (by norm_num) (by norm_num) (by norm_num)

/-! ## The floor -/
/-- The coin on one real. -/
def toss (x : ℝ) : PMF Bool := biased (.ofReal ((1 + cos (2 * π * x)) / 2))
theorem toss_noisy (b : Common.Vec n Fq) (e : Common.Vec n ℝ) (i) : toss (noisy b e i) = toss (e i) := by
  have hq : (q : ℝ) ≠ 0 := by norm_num [q]
  have : 2 * π * noisy b e i = 2 * π * e i + (((b i).val : ℤ) - q * ⌊(((b i).val : ℝ) + e i) / q⌋ : ℤ) * (2 * π) := by
    simp only [noisy, Int.fract]; push_cast; field_simp; ring
  rw [toss, this, cos_add_int_mul_two_pi, toss]
theorem toss_apply (x : ℝ) : toss x true = .ofReal ((1 + cos (2 * π * x)) / 2) ∧ toss x false = 1 - .ofReal ((1 + cos (2 * π * x)) / 2) := by
  have : ENNReal.ofReal ((1 + cos (2 * π * x)) / 2) ≤ 1 := ENNReal.ofReal_le_one.2 (by linarith [cos_le_one (2 * π * x)])
  simp [toss, biased, this]
theorem measurable_toss (b : Bool) : Measurable fun x => toss x b := by
  cases b
  · simp only [(toss_apply _).2]; fun_prop
  · simp only [(toss_apply _).1]; fun_prop
theorem accept (p : PMF Bool) : mean p (fun b => chance (pure (b = true))) = p true := by
  simp only [chance_pure, mean_ind_eq]
theorem side (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    mix ((Measure.pi fun _ : Fin (7 * 256) => μ).prod (Measure.pi fun _ : Fin (8 * 256) => ν)) wave true =
      .ofReal ((1 + ∫ x, cos (2 * π * x) ∂ν) / 2) := by
  have mp : MeasurePreserving (fun y : RealPair => y.2 0)
      ((Measure.pi fun _ : Fin (7 * 256) => μ).prod (Measure.pi fun _ : Fin (8 * 256) => ν)) ν :=
    (measurePreserving_eval (fun _ : Fin (8 * 256) => ν) 0).comp measurePreserving_snd
  have ic : Integrable (fun x => cos (2 * π * x)) ν := .of_bound (by fun_prop) 1 (.of_forall fun x => by simpa using abs_cos_le_one _)
  refine (Proof.mix_apply (k := wave) _ (fun b => (measurable_toss b).comp mp.measurable) _).trans ((mp.lintegral_comp (measurable_toss true)).trans ?_)
  simp only [(toss_apply _).1]
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x => (1 + cos (2 * π * x)) / 2) (((integrable_const 1).add ic).div_const 2)
    (.of_forall fun x => show (0 : ℝ) ≤ (1 + cos (2 * π * x)) / 2 by linarith [neg_one_le_cos (2 * π * x)]), integral_div,
    integral_add (integrable_const 1) ic]
  simp
theorem normal_cos (v : NNReal) : ∫ x, cos (2 * π * x) ∂gaussianReal 0 v = exp (-(2 * π ^ 2 * v)) := by
  have c := charFun_gaussianReal (μ := 0) (v := v) (2 * π)
  rw [charFun_apply_real] at c
  have ig : Integrable (fun x : ℝ => Complex.exp (((2 * π : ℝ) : ℂ) * x * Complex.I)) (gaussianReal 0 v) :=
    .of_bound (by fun_prop) 1 (.of_forall fun x => by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  have r := integral_re (𝕜 := ℂ) ig
  have l (x : ℝ) : RCLike.re (Complex.exp (((2 * π : ℝ) : ℂ) * x * Complex.I)) = cos (2 * π * x) := by
    rw [← Complex.ofReal_mul]; exact Complex.exp_ofReal_mul_I_re _
  simp only [c, l] at r
  have : ((2 * π : ℝ) : ℂ) * (0 : ℝ) * Complex.I - (v : ℝ) * ((2 * π : ℝ) : ℂ) ^ 2 / 2 = ((-(2 * π ^ 2 * v) : ℝ) : ℂ) := by
    push_cast; ring
  rw [r, this, ← Complex.ofReal_exp]; exact Complex.ofReal_re _
theorem even_cos : ∫ x, cos (2 * π * x) ∂(volume[|Set.Ico (0 : ℝ) q]) = 0 := by
  have z : ∫ x in Set.Ico (0 : ℝ) q, cos (2 * π * x) = 0 := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_comp_mul_left (fun x => cos x) (by positivity), integral_cos]
    have : 2 * π * (q : ℝ) = ((2 * q : ℕ) : ℝ) * π := by push_cast; ring
    rw [this, sin_nat_mul_pi]; simp
  rw [ProbabilityTheory.cond, integral_smul_measure, z, smul_zero]
theorem floor : Floor := by
  unfold Floor
  intro D
  have k (b₁ : Common.Vec 7 Fq) (b₂ : Common.Vec 8 Fq) : (fun e : RealPair => wave (noisy b₁ e.1, noisy b₂ e.2)) = wave :=
    funext fun e => toss_noisy b₂ e.2 0
  have gain (s : ℝ × ℝ) : againstReals s wave D = exp (-(2 * π ^ 2 * s.2 ^ 2)) / 2 := by
    simp only [D, againstReals, blurred, pr_chance, chance_sample, accept, k, Common.normal, evenly, side, mean_const, normal_cos, even_cos]
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), Real.coe_toNNReal _ (by positivity)]
    ring
  refine ⟨fun s => ⟨gain s, ?_⟩, fun ρ _ _ => ?_⟩
  · simp only [continuousMlwe, blurred, pr_chance, chance_sample, k, mean_const, sub_self]
  · have p : π ^ 2 ≤ 9.8702 := by nlinarith [pi_lt_d4, pi_pos]
    have low {v : ℝ} (n : ℕ) (v0 : 0 ≤ v) (h : 2 * 9.8702 * v ≤ n * 0.6931471803) : 2⁻¹ ^ (n + 1) ≤ exp (-(2 * π ^ 2 * √v ^ 2)) / 2 := by
      have e : exp (-(n * log 2)) = 2⁻¹ ^ n := by rw [exp_neg, exp_nat_mul, exp_log two_pos, inv_pow]
      have := exp_le_exp.2 (show -(n * log 2) ≤ -(2 * π ^ 2 * v) by
        nlinarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) n), mul_le_mul_of_nonneg_right p v0])
      rw [sq_sqrt v0, pow_succ]
      linarith
    rw [gain]
    simp only [narrower, (grid_eq ρ).2]
    split_ifs
    · exact low 29 (by norm_num) (by norm_num)
    · exact low 13 (by norm_num) (by norm_num)

/-! ## The control -/
theorem blurred_zero (b : Common.Vec 7 Fq × Common.Vec 8 Fq) : blurred (0, 0) floors b = pure b := by
  have z (n) : Common.normal n 0 = Measure.dirac 0 := Measure.pi_eq fun s hs => by
    simp [Measure.dirac_apply' _ (.univ_pi hs), Measure.dirac_apply' _ (hs _), Set.indicator_apply, prod_boole]
  have f {n} (c : Common.Vec n Fq) : (modq fun i => ⌊noisy c 0 i⌋) = c := funext fun i => by
    have hq : (0 : ℝ) < q := by norm_num [q]
    rw [modq, noisy, Pi.zero_apply, add_zero, Int.fract_eq_self.2 ⟨by positivity, (div_lt_one hq).2 (by exact_mod_cast (c i).val_lt)⟩,
      mul_div_cancel₀ _ hq.ne', Int.floor_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
  have e (v) : ∫⁻ e : RealPair, floors (noisy b.1 e.1, noisy b.2 e.2) v ∂(Common.normal 7 0).prod (Common.normal 8 0) = (pure b : PMF _) v := by
    simp only [z, Measure.dirac_prod_dirac, lintegral_dirac, floors, f]
  have h : HasSum (fun v => ∫⁻ e : RealPair, floors (noisy b.1 e.1, noisy b.2 e.2) v ∂(Common.normal 7 0).prod (Common.normal 8 0)) 1 := by
    simp only [e]; exact (pure b : PMF _).hasSum_coe_one
  exact (dif_pos h).trans (PMF.ext e)
theorem few {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] (f : X → X × Y) :
    mean (Common.unif (X × Y)) (fun u => ind (∃ x, f x = u)) ≤ (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  have pos : (Fintype.card X : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine (mean_unif_set (Set.range f) (Fintype.card X) ?_).trans_eq ?_
  · rw [← Set.image_univ]
    exact (Set.encard_image_le ..).trans_eq (Set.encard_univ X ▸ ENat.card_eq_coe_fintype_card)
  · rw [Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv, ENNReal.mul_inv (.inl pos) (.inl (ENNReal.natCast_ne_top _)), ← mul_assoc,
      ENNReal.mul_inv_cancel pos (ENNReal.natCast_ne_top _), one_mul]
theorem many {X : Type} [Fintype X] {k m : ℕ} (h : 2 ≤ Fintype.card X) (l : k ≤ m) :
    (Fintype.card (Fin m → X) : ℝ≥0∞)⁻¹ ≤ .ofReal (2⁻¹ ^ k) := by
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, ← ENNReal.inv_pow, ENNReal.inv_le_inv,
    Fintype.card_fun, Fintype.card_fin]
  exact_mod_cast (Nat.pow_le_pow_right two_pos l).trans (Nat.pow_le_pow_left h m)
theorem solved : Solved := by
  have draw (b) (φ : Common.Vec 7 Fq × Common.Vec 8 Fq → ℝ≥0∞) : mean (pure b : PMF _) φ = φ b := mean_pure ..
  have real (a : Square × Mat) (x) : ind (∃ y, (a.1.app y, a.2.app y) = (a.1.app x, a.2.app x)) = 1 := ind_pos ⟨x, rfl⟩
  rw [Solved, continuousMlwe, pr_chance, pr_chance]
  simp only [chance_sample, blurred_zero, draw, chance_pure, real, mean_const, ENNReal.toReal_one]
  exact sub_le_sub_left (ENNReal.toReal_le_of_le_ofReal (by positivity) (mean_le _ fun a _ => (few _).trans
    (many (by rw [ZMod.card]; norm_num [q]) (by norm_num)))) _

end Glaze.Game.UniformReals
