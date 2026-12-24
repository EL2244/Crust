import Flurry.Proof.HintWithin
import Common.Ladder.Proof.Rounded
import Common.Ladder.Proof.Law
/-! # The reduction as a program: its probability of acceptance is the mean of the recursion over its copy -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Function
open scoped ENNReal

open Common
namespace Flurry.Bridged
open Common.Gauss

variable (M : Machine)

theorem mean_single {α : Type} (p : PMF α) (z : α) : mean p (Set.indicator {z} 1) = p z := by
  unfold mean
  rw [tsum_eq_single z fun b hb => by simp [Set.indicator_of_notMem (Set.notMem_singleton_iff.2 hb)]]
  simp
theorem measurable_around_mean {σ : Place → ℝ} (hσ : ∀ i, σ i ≠ 0) (G : Pair → ℝ≥0∞) :
    Measurable fun w : Copy => mean (around σ w) G := by
  simp_rw [mean_around hσ, lintegral_countable', D_singleton]
  refine Measurable.tsum fun z => measurable_const.mul ?_
  exact ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ => (measurable_dpm _ _).comp (by fun_prop))
/-- Each mass of the distribution is a measurable function of the point. -/
def Meas {X Z : Type} [MeasurableSpace X] (κ : X → PMF Z) : Prop := ∀ z, Measurable fun x => κ x z
theorem Meas.comp {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] {κ : Y → PMF Z} (h : Meas κ) {u : X → Y}
    (hu : Measurable u) : Meas fun x => κ (u x) := fun z => (h z).comp hu
theorem meas_around {σ : Place → ℝ} (hσ : ∀ i, σ i ≠ 0) : Meas fun w : Copy => around σ w := by
  intro z
  have e : (fun w : Copy => around σ w z) = fun w : Copy => mean (around σ w) (Set.indicator {z} 1) :=
    funext fun w => (mean_single _ z).symm
  exact e ▸ measurable_around_mean hσ _

/-- A sum of weighted images of one measure. -/
theorem tsum_weighted {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [Countable Z] (ν : Measure X)
    {d : Z → X → ℝ≥0∞} {φ : Z → X → Y} {g : Z → Y → ℝ≥0∞} (hd : ∀ z, Measurable (d z)) (hφ : ∀ z, Measurable (φ z))
    (hg : ∀ z, Measurable (g z)) :
    ∑' z, ∫⁻ y, g z y ∂(ν.withDensity (d z)).map (φ z) = ∫⁻ x, ∑' z, d z x * g z (φ z x) ∂ν := by
  rw [lintegral_tsum (f := fun z x => d z x * g z (φ z x)) fun z => ((hd z).mul ((hg z).comp (hφ z))).aemeasurable]
  refine tsum_congr fun z => ?_
  rw [lintegral_map (hg z) (hφ z)]
  exact lintegral_withDensity_eq_lintegral_mul _ (hd z) ((hg z).comp (hφ z))
theorem tsum_kernel {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [Countable Z] (ν : Measure X)
    (κ : X → PMF Z) {φ : Z → X → Y} {g : Z → Y → ℝ≥0∞} (hd : Meas κ) (hφ : ∀ z, Measurable (φ z))
    (hg : ∀ z, Measurable (g z)) :
    ∑' z, ∫⁻ y, g z y ∂(ν.withDensity fun x => κ x z).map (φ z) = ∫⁻ x, mean (κ x) (fun z => g z (φ z x)) ∂ν :=
  tsum_weighted ν hd hφ hg
theorem tsum_two {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [Countable Z] (ν : Measure X)
    {κ κ' : X → PMF Z} {φ : Z → X → Y} {g : Z × Z → Y → ℝ≥0∞} (h : Meas κ) (h' : Meas κ') (hφ : ∀ z, Measurable (φ z))
    (hg : ∀ z, Measurable (g z)) :
    ∑' z : Z × Z, ∫⁻ y, g z y ∂(ν.withDensity fun x => κ x z.1 * κ' x z.2).map (φ z.2) =
      ∫⁻ x, mean (κ x) (fun a => mean (κ' x) fun c => g (a, c) (φ c x)) ∂ν := by
  rw [tsum_weighted ν (d := fun (z : Z × Z) x => κ x z.1 * κ' x z.2) (φ := fun z => φ z.2) (fun z => (h z.1).mul (h' z.2))
    (fun z => hφ z.2) hg]
  refine lintegral_congr fun x => ?_
  simp only [Common.mean, ENNReal.tsum_prod', ← ENNReal.tsum_mul_left, mul_assoc]
theorem onCopy_eq (C : Precision) (V : Copy) : onCopy C V = app C V := rfl
theorem continuous_onCopy (C : Precision) : Continuous (onCopy C) := continuous_app C
theorem continuous_draw (B : Precision) : Continuous fun p : Copy × Copy => onCopy B p.1 + p.2 :=
  ((continuous_onCopy B).comp continuous_fst).add continuous_snd
theorem continuous_left (A B : Precision) : Continuous fun p : Copy × Copy => p.1 - onCopy A (onCopy B p.1 + p.2) :=
  continuous_fst.sub ((continuous_onCopy A).comp (continuous_draw B))
theorem prod_draw (A B S : Precision) (μ : Measure Copy) [SFinite μ] {F : Copy × Copy → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p : Copy × Copy, F (onCopy B p.1 + p.2, p.1 - onCopy A (onCopy B p.1 + p.2)) ∂μ.prod (multivariateGaussian 0 S) =
      ∫⁻ V, ∫⁻ u, F (u, V - app A u) ∂N (app B V) S ∂μ := by
  rw [lintegral_prod (fun p : Copy × Copy => F (onCopy B p.1 + p.2, p.1 - onCopy A (onCopy B p.1 + p.2)))
    (hF.comp ((continuous_draw B).prodMk (continuous_left A B)).measurable).aemeasurable]
  refine lintegral_congr fun V => ?_
  rw [lintegral_shift (app B V) S (F := fun u => F (u, V - app A u))
    (hF.comp (measurable_id.prodMk (measurable_const.sub (continuous_app _).measurable)))]
  simp only [onCopy_eq]

section
variable {x : Ask} {b : Precision}
theorem round_eq (u : Copy) : x.round u = around (fun _ => 2 * √x.k) u := by rw [Ask.round]
theorem meas_round (hx : 0 < x.k) : Meas x.round := meas_around fun _ => by linarith [root_pos hx]
theorem point_eq (p : Copy × Copy) : x.point b p = onCopy (times₂ x.c * b⁻¹) p.1 + p.2 := by rw [Ask.point]
theorem tsum_after (hx : 0 < x.k) (μ : Measure Copy) (g : Pair → Copy → ℝ≥0∞) (hg : ∀ z, Measurable (g z)) :
    ∑' z, ∫⁻ V, g z V ∂M.after x b μ z = ∫⁻ p, mean (x.round (x.point b p))
      (fun z => g z (p.1 - onCopy ((times₂ x.c)ᵀ * diagonal (M.noise x)⁻¹) (x.point b p)))
      ∂μ.prod (multivariateGaussian 0 (diagonal (M.noise x) - times₂ x.c * b⁻¹ * (times₂ x.c)ᵀ)) :=
  tsum_kernel _ (fun p => x.round (x.point b p)) ((meas_round hx).comp (continuous_draw _).measurable)
    (fun _ => (continuous_left _ _).measurable) hg
theorem hasSum_after (hx : 0 < x.k) (μ : Measure Copy) [IsProbabilityMeasure μ] :
    HasSum (fun z => M.after x b μ z Set.univ) 1 := by
  have t := tsum_after M (b := b) hx μ (fun _ _ => 1) fun _ => measurable_const
  simp only [lintegral_const, one_mul, mean_const] at t
  rw [measure_univ] at t
  exact t ▸ ENNReal.summable.hasSum
theorem after_le_one (hx : 0 < x.k) (μ : Measure Copy) [IsProbabilityMeasure μ] (z : Pair) : M.after x b μ z Set.univ ≤ 1 :=
  (hasSum_after M hx μ).tsum_eq ▸ ENNReal.le_tsum (f := fun z => M.after x b μ z Set.univ) z
theorem reply_eq (hx : 0 < x.k) (μ : Measure Copy) [IsProbabilityMeasure μ] (z : Pair) :
    M.reply x b μ z = M.after x b μ z Set.univ := by
  unfold Machine.reply
  rw [dif_pos (hasSum_after M hx μ)]
  rfl
end

/-! ## The run of a player against the reduction's host -/
/-- The host of `beside`. -/
def hosted : (x : Bytes ⊕ Ask) → Precision × Measure Copy →
    P (Two (fun _ => Out) (fun _ : Ask => Option Pair) x × (Precision × Measure Copy))
  | .inl y, s => (·, s) <$> call y
  | .inr x, s => sample (M.answer x s)
theorem beside_eq (p : Pl) (s : Precision × Measure Copy) : beside M.answer p s = Prod.fst <$> p.serve (hosted M) s := by
  unfold beside
  congr 2
  funext x s
  cases x <;> rfl
/-- `H` as a random oracle, with its table as the state. -/
def H : (y : Bytes) → Tab → PMF (Out × Tab) := (Env.random fun _ : Bytes => unif Out).answer
theorem H_some {T : Tab} {y : Bytes} {o : Out} (h : T y = some o) : H y T = PMF.pure (o, T) := by
  simp [H, Env.random, h]
theorem H_none {T : Tab} {y : Bytes} (h : T y = none) : H y T = (unif Out).map fun v => (v, update T y (some v)) := by
  simp only [H, Env.random, h]
  convert rfl
/-- The probability of a true first part. -/
def wins {γ : Type} (q : P (Prop × γ)) (T : Tab) : ℝ≥0∞ := ((lawWith H q T).map fun r => r.1.1) True
theorem win_fst {γ : Type} (q : P (Prop × γ)) (T : Tab) : Ladder.win H (Prod.fst <$> q) T = wins q T := by
  rw [Ladder.win, Ladder.lawWith_map, PMF.map_comp]; rfl

theorem integral_after_smul (μ' : Measure Copy) (c : ℝ≥0∞) (g : Copy → ℝ≥0∞) : ∫⁻ V, g V ∂(c • μ') = c * ∫⁻ V, g V ∂μ' :=
  lintegral_smul_measure _ _

theorem mass_one {ν : Measure Copy} (h0 : ν Set.univ ≠ 0) (h1 : ν Set.univ ≠ ⊤) :
    IsProbabilityMeasure ((ν Set.univ)⁻¹ • ν) :=
  ⟨by rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 h1]⟩

theorem term (g : Copy → ℝ≥0∞) (ν : Measure Copy) (W : ℝ≥0∞)
    (hW : ν Set.univ ≠ 0 → ν Set.univ ≠ ⊤ → W = ∫⁻ V, g V ∂((ν Set.univ)⁻¹ • ν)) (h1 : ν Set.univ ≠ ⊤) :
    ν Set.univ * W = ∫⁻ V, g V ∂ν := by
  by_cases h0 : ν Set.univ = 0
  · rw [h0, zero_mul, Measure.measure_univ_eq_zero.1 h0, lintegral_zero_measure]
  · rw [hW h0 h1, integral_after_smul, ← mul_assoc, ENNReal.mul_inv_cancel h0 h1, one_mul]

theorem wins_serve (p : Pl) :
    ∀ (T : Tab) (b : Precision) (μ : Measure Copy) [IsProbabilityMeasure μ],
    wins (p.serve (hosted M) (b, μ)) T = ∫⁻ V, bridged M p T b V ∂μ := by
  induction p with
  | ret a =>
    intro T b μ _
    simp only [Prog.serve, wins, lawWith, PMF.pure_map, PMF.pure_apply, bridged, lintegral_const, measure_univ, mul_one]
    by_cases ha : a <;> simp [ha]
  | draw q k ih =>
    intro T b μ _
    simp only [Prog.serve, wins, lawWith, PMF.map_bind, PMF.bind_apply, bridged]
    rw [lintegral_mean _ _ fun x => measurable_bridged M _ _ _]
    exact tsum_congr fun x => congrArg _ (ih x T b μ)
  | ask x k ih =>
    intro T b μ _
    rcases x with y | x
    · have e : (Prog.ask (Sum.inl y) k).serve (hosted M) (b, μ) = Prog.ask y fun o => (k o).serve (hosted M) (b, μ) := rfl
      rw [e]
      simp only [wins, lawWith, PMF.map_bind]
      cases hT : T y with
      | some o =>
        simp only [bridged, hT, H_some hT, PMF.pure_bind]
        exact ih o T b μ
      | none =>
        simp only [bridged, hT, H_none hT, PMF.bind_map, PMF.bind_apply, Function.comp_def]
        rw [lintegral_mean _ _ fun o => measurable_bridged M _ _ _]
        exact tsum_congr fun o => congrArg _ (ih o _ b μ)
    · have e : (Prog.ask (Sum.inr x) k).serve (hosted M) (b, μ) =
          Prog.draw (M.answer x (b, μ)) fun r => (k r.1).serve (hosted M) r.2 := rfl
      rw [e]
      simp only [wins, lawWith, PMF.map_bind, PMF.bind_apply]
      change mean (M.answer x (b, μ)) (fun r => wins ((k r.1).serve (hosted M) r.2) T) = _
      simp only [bridged_hint M k T b _ x]
      unfold Machine.answer
      by_cases hx : M.Takes x b
      · simp only [if_pos hx, mean_map']
        have t (z : Pair) : M.reply x b μ z * wins ((k (some z)).serve (hosted M)
            (M.less x b, (M.after x b μ z Set.univ)⁻¹ • M.after x b μ z)) T =
            ∫⁻ V, bridged M (k (some z)) T (M.less x b) V ∂M.after x b μ z := by
          rw [reply_eq M hx.1 μ]
          refine term _ _ _ (fun h0 h1 => ?_) (ne_top_of_le_ne_top ENNReal.one_ne_top (after_le_one M hx.1 μ z))
          have := mass_one h0 h1
          exact ih (some z) T _ _
        refine (tsum_congr t).trans ((tsum_after M hx.1 μ (fun z => bridged M (k (some z)) T (M.less x b))
          fun _ => measurable_bridged M _ _ _).trans ?_)
        rw [← prod_draw _ _ _ μ (measurable_next M k T b hx.1)]
        simp only [next, round_eq, point_eq]
      · simp only [if_neg hx, mean_pure']
        exact ih none T b μ
end Flurry.Bridged
