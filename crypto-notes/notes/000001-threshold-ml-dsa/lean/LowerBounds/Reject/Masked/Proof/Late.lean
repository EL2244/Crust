import LowerBounds.Reject.Masked.Proof.LatePart
/-! # The later levels cost at most their errors -/
noncomputable section
namespace LowerBounds.Reject.Masked
open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal InnerProductSpace

namespace Late

/-- Roots of numbers whose weighted sum is bounded. -/
theorem sum_roots {κ : Type} (t : Finset κ) {c : κ → ℝ} (hc : ∀ i, 0 < c i) {X : κ → ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C)
    (h : ∑ i ∈ t, ENNReal.ofReal (1 / c i) * X i ≤ ENNReal.ofReal C) :
    (∀ i ∈ t, X i ≠ ∞) ∧ ∑ i ∈ t, √(X i).toReal ≤ √(∑ i ∈ t, c i) * √C := by
  have fin : ∀ i ∈ t, X i ≠ ∞ := fun i hi hX => by
    have := (single_le_sum (f := fun i => ENNReal.ofReal (1 / c i) * X i) (fun _ _ => zero_le) hi).trans h
    rw [hX, ENNReal.mul_top (by simpa using hc i)] at this
    exact ENNReal.ofReal_ne_top (top_le_iff.1 this)
  refine ⟨fin, ?_⟩
  have h' : ∑ i ∈ t, 1 / c i * (X i).toReal ≤ C := by
    rw [← ENNReal.ofReal_le_ofReal_iff hC, ENNReal.ofReal_sum_of_nonneg fun i _ => by have := hc i; positivity]
    refine le_trans (sum_le_sum fun i hi => ?_) h
    rw [ENNReal.ofReal_mul (one_div_nonneg.2 (hc i).le), ENNReal.ofReal_toReal (fin i hi)]
  calc _ = ∑ i ∈ t, √(c i) * √(1 / c i * (X i).toReal) := sum_congr rfl fun i _ => by
        rw [← sqrt_mul (hc i).le, ← mul_assoc, mul_one_div_cancel (hc i).ne', one_mul]
    _ ≤ √(∑ i ∈ t, c i) * √(∑ i ∈ t, 1 / c i * (X i).toReal) :=
        sum_sqrt_mul_sqrt_le t (fun i => (hc i).le) fun i => by have := hc i; positivity
    _ ≤ _ := by gcongr

variable {α β ι D : Type} {T L : ℕ} [Fintype α] [Fintype β] [Fintype ι] [MeasurableSpace D] {F : Frame α β ι D T L}
  {θ Γ : Fin (L + 1) → ℝ} {b2 l j K ρ s ε : ℝ}

omit [Fintype ι] in
theorem lintegral_all (h : F.Sound θ Γ b2 l j) {f : D × Euc β × Euc α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂F.data.prod ((normal β).prod (normal α)) = ∫⁻ d, ∫⁻ z, ∫⁻ g, f (d, z, g) ∂normal α ∂normal β ∂F.data := by
  have := h.1
  rw [lintegral_prod _ hf.aemeasurable]
  exact lintegral_congr fun d => lintegral_prod _ (hf.comp measurable_prodMk_left).aemeasurable

omit [Fintype ι] in
theorem integrable_dens (h : F.Sound θ Γ b2 l j) :
    Integrable (fun p : D × Euc β × Euc α => F.dens p.1 p.2.1 p.2.2) (F.data.prod ((normal β).prod (normal α))) := by
  refine ⟨(measurable_dens h).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => dens_nonneg _ _ _)).2 ?_⟩
  rw [lintegral_all h (measurable_dens h).ennreal_ofReal, ← pass_eq h]
  exact (pass_le_one h).trans_lt ENNReal.one_lt_top

omit [Fintype ι] in
theorem integrable_mul (h : F.Sound θ Γ b2 l j) {f : D → Euc β → Euc α → ℝ}
    (hf : Measurable fun p : D × Euc β × Euc α => f p.1 p.2.1 p.2.2)
    (fin : ∫⁻ d, ∫⁻ z, ∫⁻ g, ENNReal.ofReal (ratio (F.B d) z g) * ‖f d z g‖ₑ ^ 2 ∂normal α ∂normal β ∂F.data ≠ ∞) :
    Integrable (fun p : D × Euc β × Euc α => F.dens p.1 p.2.1 p.2.2 * f p.1 p.2.1 p.2.2)
      (F.data.prod ((normal β).prod (normal α))) := by
  have hm : Measurable fun p : D × Euc β × Euc α => ratio (F.B p.1) p.2.1 p.2.2 * f p.1 p.2.1 p.2.2 ^ 2 :=
    (measurable_ratio h).mul (hf.pow_const 2)
  have i2 : Integrable (fun p : D × Euc β × Euc α => ratio (F.B p.1) p.2.1 p.2.2 * f p.1 p.2.1 p.2.2 ^ 2)
      (F.data.prod ((normal β).prod (normal α))) := by
    have r0 : ∀ d z g, 0 ≤ ratio (F.B d) z g := fun _ _ _ => (exp_pos _).le
    refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p =>
      mul_nonneg (r0 _ _ _) (sq_nonneg _))).2 ?_⟩
    rw [lintegral_all h hm.ennreal_ofReal]
    refine lt_of_eq_of_lt ?_ fin.lt_top
    refine lintegral_congr fun d => lintegral_congr fun z => lintegral_congr fun g => ?_
    rw [ENNReal.ofReal_mul (r0 _ _ _), Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  refine ((integrable_dens h).add i2).mono' ((measurable_dens h).mul hf).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  have a := dens_nonneg (F := F) p.1 p.2.1 p.2.2
  have b := dens_le h p.1 p.2.1 p.2.2
  rw [Pi.add_apply, norm_mul, Real.norm_of_nonneg a, Real.norm_eq_abs, ← sq_abs (f p.1 p.2.1 p.2.2)]
  generalize |f p.1 p.2.1 p.2.2| = x, F.dens p.1 p.2.1 p.2.2 = u, ratio (F.B p.1) p.2.1 p.2.2 = v at a b ⊢
  nlinarith [mul_nonneg a (sq_nonneg (x - 1 / 2)), mul_nonneg (sub_nonneg.2 b) (sq_nonneg x)]

/-- One level: the means of its functions on passes. -/
theorem one_level (h1 : TiltBound) (h2 : PartSum) (h3 : PartMean) (h4 : PartSmooth) (h5 : PartNorm)
    (h : F.Sound θ Γ b2 l j) (hj : 0 < j) (hS : F.LateShape) (hE : F.LateError ε) (hs : 1 < s) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hρ : ρ ^ 2 = (s - 1) / (s + 1)) {r : Fin (L + 1)} (hr : θ r + from' θ (r + 1) < ρ ^ 2) (hθ : 0 < θ r)
    (hc : 0 ≤ rise K ρ θ r) :
    (∀ J, F.level J ≤ r → Integrable (fun p : D × Euc β × Euc α => F.dens p.1 p.2.1 p.2.2 * piece F θ K J r p.1 p.2.1 p.2.2)
      (F.data.prod ((normal β).prod (normal α)))) ∧
    ∑ J with F.level J ≤ r, |∫ p, F.dens p.1 p.2.1 p.2.2 * piece F θ K J r p.1 p.2.1 p.2.2
      ∂F.data.prod ((normal β).prod (normal α))| ≤ 2 * √(ε * F.pass.toReal) *
        (√(∑ J with F.level J ≤ r, F.cost J) * √(exp ((s - 1) * b2 / 2) * rise K ρ θ r)) := by
  have hr1 : θ r + from' θ (r + 1) < 1 := hr.trans (pow_lt_one₀ hρ0.le hρ1 two_ne_zero)
  have hC : 0 ≤ exp ((s - 1) * b2 / 2) * rise K ρ θ r := mul_nonneg (exp_pos _).le hc
  have a := sum_squares (K := K) h1 h2 h4 h5 h hj hS hs hρ0 hρ1 hρ hr hθ fun _ => ⊥
  simp only [mix, Submodule.starProjection_bot, zero_apply, sub_zero, add_zero, lintegral_const,
    measure_univ, mul_one] at a
  obtain ⟨a1, a2⟩ := sum_roots _ hS.2.2.2.1 hC a
  obtain ⟨b1, b2⟩ := sum_roots _ hS.2.2.2.1 hC (sum_squares (K := K) h1 h2 h4 h5 h hj hS hs hρ0 hρ1 hρ hr hθ F.U)
  refine ⟨fun J hJ => integrable_mul h (measurable_piece h2 h hr1 J) (a1 J (mem_filter.2 ⟨mem_univ _, hJ⟩)), ?_⟩
  refine (sum_le_sum fun J hJ => hE J (piece F θ K J r) _ _ (measurable_piece h2 h hr1 J)
    (piece_blind hS (mem_filter.1 hJ).2) (piece_mean h3 h hS hr1 (mem_filter.1 hJ).2) (sqrt_nonneg _) (sqrt_nonneg _)
    (by rw [sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (a1 J hJ)])
    (by rw [sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (b1 J hJ)])).trans ?_
  rw [← mul_sum, sum_add_distrib, mul_comm 2, mul_assoc, two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add a2 b2) (sqrt_nonneg _)

end Late

open Late in
theorem lateStep_of (h1 : TiltBound) (h2 : PartSum) (h3 : PartMean) (h4 : PartSmooth) (h5 : PartNorm) : LateStep := by
  intro α β ι D T L _ _ _ _ F θ Γ b2 l j ε K s h hj hS hE hε hs hϱ
  have := h.1
  have h0 := h.2.2.2.2.2.2.2.1
  have hsum := h.2.2.2.2.2.2.2.2.1
  have hq : 0 < (s - 1) / (s + 1) := div_pos (sub_pos.2 hs) (by linarith)
  obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ, 0 < ρ ∧ ρ ^ 2 = (s - 1) / (s + 1) := ⟨_, sqrt_pos.2 hq, sq_sqrt hq.le⟩
  have hρ1 : ρ < 1 := by
    rw [← pow_lt_one_iff_of_nonneg hρ0.le two_ne_zero, hρ, div_lt_one (by linarith)]; linarith
  have eϱ : (s + 1) / (s - 1) * (1 - θ 0) = (1 - θ 0) / ρ ^ 2 := by rw [hρ, div_div_eq_mul_div]; ring
  rw [eϱ] at hϱ ⊢
  rw [div_lt_one (by positivity)] at hϱ
  set μ := F.data.prod ((normal β).prod (normal α))
  set S := univ.filter fun r : Fin (L + 1) => r ≠ 0 ∧ θ r ≠ 0 with hSdef
  have hS1 : ∀ r ∈ S, θ r + from' θ (r + 1) < ρ ^ 2 ∧ 0 < θ r := fun r hr =>
    ⟨room h hϱ (mem_filter.1 hr).2.1, (h0 r).lt_of_ne' (mem_filter.1 hr).2.2⟩
  obtain ⟨d₀⟩ := nonempty_of_isProbabilityMeasure F.data
  obtain ⟨z₀, hz₀⟩ := (ae_good h hj d₀).exists
  have hc : ∀ r ∈ S, 0 ≤ rise K ρ θ r := fun r hr =>
    (long_norm h5 h hρ0 (hS1 r hr).1 (hS1 r hr).2 hz₀ (e := 0) (inner_zero_left _)).1
  have lev := fun r hr => one_level h1 h2 h3 h4 h5 h hj hS hE hs hρ0 hρ1 hρ (hS1 r hr).1 (hS1 r hr).2 (hc r hr)
  have drop : ∀ G : Fin (L + 1) → ℝ, (∀ r, θ r = 0 → G r = 0) → ∑ r ∈ S, G r = ∑ r with r ≠ 0, G r := fun G hG => by
    refine sum_subset (fun r hr => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hr).2.1⟩) fun r hr hr' => hG r ?_
    by_contra hn
    exact hr' (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hr).2, hn⟩)
  have rises : ∑ r ∈ S, rise K ρ θ r ≤ both K ((1 - θ 0) / ρ ^ 2) := by
    rw [drop _ fun r hr => by rw [rise, from_step θ r, hr, zero_add, sub_self]]
    simp only [rise]
    rw [telescope fun n => both K (from' θ n / ρ ^ 2), from_late hsum]
    exact sub_le_self _ (div_nonneg measureReal_nonneg (sq_nonneg _))
  set W : D × Euc β × Euc α → ℝ := fun p => cut K (1 - θ 0) ⟪∑ r with r ≠ 0, F.dir θ p.1 p.2.1 r, p.2.2⟫_ℝ with hW
  have mW : Measurable W := by
    have : Measurable fun p : D × Euc β × Euc α => ∑ r with r ≠ 0, F.dir θ p.1 p.2.1 r := Finset.measurable_sum _ fun r _ =>
      comp₂ (fun d z => F.dir θ d z r) (measurable_dir h r) measurable_fst measurable_snd.fst
    exact Measurable.fun_comp (measurable_cut K _) (this.inner measurable_snd.snd)
  have iW : Integrable (fun p : D × Euc β × Euc α => F.dens p.1 p.2.1 p.2.2 * W p) μ :=
    (integrable_dens h).mul_bdd (c := 1 / tail K) mW.aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (cut_nonneg _ _ _)]; exact cut_le _ _ _)
  have good : ∀ᵐ p ∂μ, Good F θ p.1 p.2.1 := by
    have hm : MeasurableSet {p : D × Euc β × Euc α | Good F θ p.1 p.2.1} :=
      (measurable_fst.prodMk measurable_snd.fst) (measurableSet_good h)
    refine (Measure.ae_prod_iff_ae_ae hm).2 (ae_of_all _ fun d => ?_)
    exact Measure.quasiMeasurePreserving_fst.ae (ae_good h hj d)
  have split : ∀ᵐ p ∂μ, F.dens p.1 p.2.1 p.2.2 * W p - F.dens p.1 p.2.1 p.2.2 =
      ∑ r ∈ S, ∑ J with F.level J ≤ r, F.dens p.1 p.2.1 p.2.2 * piece F θ K J r p.1 p.2.1 p.2.2 := by
    filter_upwards [good] with p hp
    simp only [← mul_sum]
    rw [sum_congr rfl fun r hr => piece_sum h2 h hS ((hS1 r hr).1.trans (pow_lt_one₀ hρ0.le hρ1 two_ne_zero)) hp p.2.2,
      drop _ fun r hr => by
        rw [from_step θ r, from_step (F.dir θ p.1 p.2.1) r, hr, norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
          ((norm_dir h hp r).trans hr)), zero_add, zero_add, sub_self],
      telescope fun n => cut K (from' θ n) ⟪from' (F.dir θ p.1 p.2.1) n, p.2.2⟫_ℝ, from_end, from_end, inner_zero_left,
      cut_zero, from_late hsum, from_one, mul_sub, mul_one]
  have e1 : F.pass = ENNReal.ofReal (∫ p, F.dens p.1 p.2.1 p.2.2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_dens h) (ae_of_all _ fun p => dens_nonneg _ _ _),
      lintegral_all h (measurable_dens h).ennreal_ofReal, pass_eq h]
  have e2 : F.passLate θ K = ENNReal.ofReal (∫ p, F.dens p.1 p.2.1 p.2.2 * W p ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal iW (ae_of_all _ fun p => mul_nonneg (dens_nonneg _ _ _) (cut_nonneg _ _ _)),
      lintegral_all h ((measurable_dens h).fun_mul mW).ennreal_ofReal]
    rfl
  have e3 : ∫ p, F.dens p.1 p.2.1 p.2.2 * W p ∂μ - ∫ p, F.dens p.1 p.2.1 p.2.2 ∂μ =
      ∑ r ∈ S, ∑ J with F.level J ≤ r, ∫ p, F.dens p.1 p.2.1 p.2.2 * piece F θ K J r p.1 p.2.1 p.2.2 ∂μ := by
    rw [← integral_sub iW (integrable_dens h), integral_congr_ae split, integral_finsetSum _ fun r hr =>
      integrable_finsetSum _ fun J hJ => (lev r hr).1 J (mem_filter.1 hJ).2]
    exact sum_congr rfl fun r hr => integral_finsetSum _ fun J hJ => (lev r hr).1 J (mem_filter.1 hJ).2
  have e4 : |∫ p, F.dens p.1 p.2.1 p.2.2 * W p ∂μ - ∫ p, F.dens p.1 p.2.1 p.2.2 ∂μ| ≤ 2 * √(ε * F.pass.toReal) *
      exp ((s - 1) * b2 / 4) * √(both K ((1 - θ 0) / ρ ^ 2) * ∑ r ∈ S, ∑ J with F.level J ≤ r, F.cost J) := by
    have hΛ : ∀ r, 0 ≤ ∑ J with F.level J ≤ r, F.cost J := fun r => sum_nonneg fun J _ => (hS.2.2.2.1 J).le
    rw [e3]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun r hr => (abs_sum_le_sum_abs _ _).trans (lev r hr).2).trans ?_)
    rw [← mul_sum, mul_assoc _ (exp _)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have ex : √(exp ((s - 1) * b2 / 2)) = exp ((s - 1) * b2 / 4) := by
      rw [sqrt_eq_iff_mul_self_eq_of_pos (exp_pos _), ← exp_add]; congr 1; ring
    calc _ = exp ((s - 1) * b2 / 4) * ∑ r ∈ S, √(∑ J with F.level J ≤ r, F.cost J) * √(max (rise K ρ θ r) 0) := by
          rw [mul_sum]
          refine sum_congr rfl fun r hr => ?_
          rw [sqrt_mul (exp_pos _).le, ex, max_eq_left (hc r hr)]; ring
      _ ≤ exp ((s - 1) * b2 / 4) * (√(∑ r ∈ S, ∑ J with F.level J ≤ r, F.cost J) * √(∑ r ∈ S, max (rise K ρ θ r) 0)) :=
          mul_le_mul_of_nonneg_left (sum_sqrt_mul_sqrt_le S hΛ fun r => le_max_right _ _) (exp_pos _).le
      _ ≤ _ := by
          rw [sum_congr rfl fun r hr => max_eq_left (hc r hr), mul_comm (both _ _), sqrt_mul (sum_nonneg fun r _ => hΛ r)]
          gcongr
  refine e1.le.trans ?_
  rw [e2, ← ENNReal.ofReal_add (integral_nonneg fun p => mul_nonneg (dens_nonneg _ _ _) (cut_nonneg _ _ _)) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith [neg_abs_le (∫ p, F.dens p.1 p.2.1 p.2.2 * W p ∂μ - ∫ p, F.dens p.1 p.2.1 p.2.2 ∂μ)])

end LowerBounds.Reject.Masked
