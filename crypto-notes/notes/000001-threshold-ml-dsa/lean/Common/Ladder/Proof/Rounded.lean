import Common.Ladder.Statement.Convolve
import Common.Ladder.Proof.Law
import Common.Tools.Mean
/-! # MLWE with a rounded secret, one fraction at a time -/
noncomputable section
namespace Common.Ladder
open Classical Function MeasureTheory ProbabilityTheory
open scoped ENNReal

abbrev Reals := Vec 5 ℝ × Vec 6 ℝ
def rounded (e : Reals) : Pair := (fun i => round (e.1 i), fun i => round (e.2 i))
def fraction (e : Reals) : Reals := (fun i => e.1 i - round (e.1 i), fun i => e.2 i - round (e.2 i))
/-- Given the fraction `f` of a Gaussian vector, its rounded part is a discrete Gaussian around `-f`. -/
def Fraction (a1 a2 : ℝ) : Prop := ∀ G : Reals → Pair → ℝ≥0∞, (∀ s, Measurable fun f => G f s) →
  ∫⁻ e, G (fraction e) (rounded e) ∂(normal 5 a1).prod (normal 6 a2) =
    ∫⁻ e, mean (gaussAt a1 a2 (-fraction e)) (G (fraction e)) ∂(normal 5 a1).prod (normal 6 a2)

theorem coin_true {x : ℝ≥0∞} (hx : x ≤ 1) : coin x True = x := by
  have h : ∑ b : Prop, (if b then x else 1 - x) = 1 := by
    rw [Fintype.univ_Prop, Finset.sum_pair (by simp)]; simpa using add_tsub_cancel_of_le hx
  unfold coin; simp only; rw [dif_pos h]; simp
variable {D : Mat → Reals → Vec 6 Fq → ℝ≥0∞}
/-- The program that accepts with the probability that `D` gives at the fraction `f`. -/
def flips (D : Mat → Reals → Vec 6 Fq → ℝ≥0∞) (f : Reals) : World.rom.Distinguisher (Vec 6 Fq) :=
  fun a t => sample (coin (D a.2 f t))
theorem pr_flips {β : Type} (hD : ∀ A f t, D A f t ≤ 1) (f : Reals) (χ : PMF β) (g : Mat → β → Vec 6 Fq) :
    World.rom.Pr (World.rom.matrix >>= fun a => sample χ >>= fun s => flips D f a (g a.2 s)) =
      (mean (unif Mat) fun A => mean χ fun s => D A f (g A s)).toReal := by
  have e : ∀ (x : ℝ≥0∞) s, x ≤ 1 → win World.rom.env.answer (sample (coin x)) s = x := fun x s hx => by
    rw [win, lawWith_sample, PMF.map_comp]; exact (congrFun (congrArg _ (PMF.map_id _)) True).trans (coin_true hx)
  rw [World.Pr, pr_eq]
  congr 1
  refine (mean_congr _ fun s _ => ?_).trans (mean_const World.rom.env.start _)
  refine (win_sample_bind _ (unif (Rho × Mat)) _ s).trans ?_
  simp only [win_sample_bind, flips, e _ _ (hD _ _ _)]
  exact (mean_unif_prod fun a : Rho × Mat => mean χ fun s => D a.2 f (g a.2 s)).trans
    (mean_const (unif Rho) (mean (unif Mat) fun A => mean χ fun s => D A f (g A s)))
/-- The two runs at one fraction. -/
def realAt (a1 a2 : ℝ) (D : Mat → Reals → Vec 6 Fq → ℝ≥0∞) (f : Reals) : ℝ≥0∞ :=
  mean (unif Mat) fun A => mean (gaussAt a1 a2 (-f)) fun s => D A f (image A s)
def uniformAt (D : Mat → Reals → Vec 6 Fq → ℝ≥0∞) (f : Reals) : ℝ≥0∞ := mean (unif Mat) fun A => mean (unif _) (D A f)
theorem measurable_mean {β X : Type} [Countable β] [MeasurableSpace X] (p : PMF β) {g : X → β → ℝ≥0∞}
    (hg : ∀ b, Measurable fun x => g x b) : Measurable fun x => mean p (g x) :=
  Measurable.tsum fun b => (hg b).const_mul _
theorem measurable_fraction : Measurable fraction := by
  have h : Measurable fun x : ℝ => x - round x := measurable_id.sub ((measurable_of_countable _).comp (by
    simp only [show (round : ℝ → ℤ) = fun x => ⌊x + 1 / 2⌋ from funext round_eq]
    exact Int.measurable_floor.comp (measurable_id.add_const _)))
  exact (Measurable.of_eval fun i => h.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
    (Measurable.of_eval fun i => h.comp ((measurable_pi_apply i).comp measurable_snd))
instance (n : ℕ) (a : ℝ) : IsProbabilityMeasure (normal n a) := by unfold normal; infer_instance

theorem lintegral_rpow_le {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {g : X → ℝ≥0∞}
    (hg : Measurable g) {α : ℝ} (hα : 1 < α) : ∫⁻ x, g x ^ (1 - 1 / α) ∂μ ≤ (∫⁻ x, g x ∂μ) ^ (1 - 1 / α) := by
  have h0 : 0 < 1 - 1 / α := by rw [sub_pos, div_lt_one (by linarith)]; exact hα
  have hc : (1 - 1 / α)⁻¹.HolderConjugate α := ⟨by simp, by positivity, by linarith⟩
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc (f := fun x => g x ^ (1 - 1 / α)) (g := fun _ => 1)
    (hg.pow_const _).aemeasurable aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ← ENNReal.rpow_mul, mul_inv_cancel₀ h0.ne', ENNReal.rpow_one, ENNReal.one_rpow,
    lintegral_const, measure_univ] at this
  rwa [one_div (1 - 1 / α)⁻¹, inv_inv] at this

theorem roundedSecret_of (wide : WideGaussian) (frac : ∀ a1 a2, 2 ≤ a1 → 2 ≤ a2 → Fraction a1 a2) : RoundedSecret := by
  intro a1 a2 D ε h1 h2 hD hm hε
  set μ := (normal 5 a1).prod (normal 6 a2)
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0)
  have r1 : ∀ f, realAt a1 a2 D f ≤ 1 := fun f => mean_le_one _ fun _ => mean_le_one _ fun _ => hD ..
  have u1 : ∀ f, uniformAt D f ≤ 1 := fun f => mean_le_one _ fun _ => mean_le_one _ fun _ => hD ..
  have rt : ∀ f, realAt a1 a2 D f ≠ ⊤ := fun f => ne_top_of_le_ne_top ENNReal.one_ne_top (r1 f)
  have ut : ∀ f, uniformAt D f ≠ ⊤ := fun f => ne_top_of_le_ne_top ENNReal.one_ne_top (u1 f)
  have eR : realR a1 a2 D = (∫⁻ e, realAt a1 a2 D (fraction e) ∂μ).toReal := by
    have := frac a1 a2 h1 h2 (fun f s => mean (unif Mat) fun A => D A f (image A s)) fun s =>
      measurable_mean _ fun A => hm A _
    simp only [realR, runR, mean_pure']
    refine congrArg _ (this.trans (lintegral_congr fun e => mean_comm ..))
  have eU : uniformR a1 a2 D = (∫⁻ e, uniformAt D (fraction e) ∂μ).toReal := rfl
  have mU : Measurable fun e => uniformAt D (fraction e) :=
    (measurable_mean _ fun A => measurable_mean _ fun t => hm A t).comp measurable_fraction
  have iR : ∫⁻ e, realAt a1 a2 D (fraction e) ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono fun e => r1 _).trans (by simp))
  have iU : ∫⁻ e, uniformAt D (fraction e) ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono fun e => u1 _).trans (by simp))
  have oR : ∀ f, onReal .rom (gaussAt a1 a2 (-f)) (flips D f) = (realAt a1 a2 D f).toReal := fun f => pr_flips hD f _ image
  have oU : ∀ f, onUniform .rom (flips D f) = (uniformAt D f).toReal := fun f => pr_flips hD f _ fun _ t => t
  have W := fun f => wide .rom a1 a2 (-f) (flips D f) h1 h2
  have adv : ∀ f, World.rom.mlwe (gaussAt a1 a2 (-f)) (flips D f) = (realAt a1 a2 D f).toReal - (uniformAt D f).toReal :=
    fun f => by rw [← oR, ← oU]; rfl
  have he : ∀ f, |World.rom.mlwe65 (widenM (restAt a1 a2 (-f)) (flips D f))| ≤ ε := hε
  have sum : ∫⁻ e, ENNReal.ofReal ε + uniformAt D (fraction e) ∂μ = .ofReal (ε + uniformR a1 a2 D) := by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, eU,
      ENNReal.ofReal_add ε0 ENNReal.toReal_nonneg, ENNReal.ofReal_toReal iU]
  have part : ∀ f, ENNReal.ofReal ε + uniformAt D f = .ofReal (ε + (uniformAt D f).toReal) := fun f => by
    rw [ENNReal.ofReal_add ε0 ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ut f)]
  have u0 : 0 ≤ uniformR a1 a2 D := ENNReal.toReal_nonneg
  refine ⟨rfl, ?_, ?_, fun α hα => ?_⟩
  · set δ := ε + 640 * slack a1 + 768 * slack a2
    have near : ∀ f, |(realAt a1 a2 D f).toReal - (uniformAt D f).toReal| ≤ δ := fun f => by
      have a := abs_le.1 (W f).1; have b := abs_le.1 (he f)
      rw [adv] at a
      exact abs_le.2 ⟨by simp only [δ]; linarith [a.1, b.1], by simp only [δ]; linarith [a.2, b.2]⟩
    have δ0 : 0 ≤ δ := (abs_nonneg _).trans (near 0)
    have step : ∀ g g' : Reals → ℝ≥0∞, (∀ f, g f ≠ ⊤) → (∀ f, g' f ≠ ⊤) → ∫⁻ e, g' (fraction e) ∂μ ≠ ⊤ →
        (∀ f, (g f).toReal ≤ (g' f).toReal + δ) →
        (∫⁻ e, g (fraction e) ∂μ).toReal ≤ (∫⁻ e, g' (fraction e) ∂μ).toReal + δ := fun g g' t t' i h => by
      refine toReal_le_add_ofReal i δ0 ((lintegral_mono (g := fun e => g' (fraction e) + .ofReal δ) fun e => ?_).trans ?_)
      · show g _ ≤ g' _ + _
        rw [← ENNReal.ofReal_toReal (t _), ← ENNReal.ofReal_toReal (t' _), ← ENNReal.ofReal_add ENNReal.toReal_nonneg δ0]
        exact ENNReal.ofReal_le_ofReal (h _)
      · rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    have a := step _ _ rt ut iU fun f => by linarith [(abs_le.1 (near f)).2]
    have b := step _ _ ut rt iR fun f => by linarith [(abs_le.1 (near f)).1]
    show |realR a1 a2 D - uniformR a1 a2 D| ≤ δ
    rw [eR, eU]; exact abs_le.2 ⟨by linarith, by linarith⟩
  · set k := Real.exp (1280 * slack a1 + 1536 * slack a2)
    have k0 : 0 ≤ k := (Real.exp_pos _).le
    rw [eR]
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg k0 (add_nonneg ε0 u0)) ?_
    rw [ENNReal.ofReal_mul k0, ← sum, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun e => ?_
    show realAt a1 a2 D _ ≤ _
    rw [part, ← ENNReal.ofReal_mul k0, ← ENNReal.ofReal_toReal (rt _), ← oR, ← oU]
    exact ENNReal.ofReal_le_ofReal ((W _).2.1.trans (by gcongr; exact (abs_le.1 (he _)).2))
  · set k := Real.exp (α * (640 * slack a1 ^ 2 + 768 * slack a2 ^ 2))
    have k0 : 0 ≤ k := (Real.exp_pos _).le
    have h0 : 0 < 1 - 1 / α := by rw [sub_pos, div_lt_one (by linarith)]; exact hα
    rw [eR]
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg k0 (Real.rpow_nonneg (add_nonneg ε0 u0) _)) ?_
    rw [ENNReal.ofReal_mul k0, ← ENNReal.ofReal_rpow_of_nonneg (add_nonneg ε0 u0) h0.le, ← sum]
    refine le_trans ?_ (mul_le_mul_right (lintegral_rpow_le μ (g := fun e => .ofReal ε + uniformAt D (fraction e)) (measurable_const.add mU) hα) _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun e => ?_
    show realAt a1 a2 D _ ≤ _ * (_ + uniformAt D _) ^ _
    rw [part, ENNReal.ofReal_rpow_of_nonneg (add_nonneg ε0 ENNReal.toReal_nonneg) h0.le, ← ENNReal.ofReal_mul k0,
      ← ENNReal.ofReal_toReal (rt _), ← oR, ← oU]
    refine ENNReal.ofReal_le_ofReal (((W _).2.2 α hα).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ?_ (by gcongr; exact (abs_le.1 (he _)).2) h0.le) k0))
    have a := (W (fraction e)).2.1
    have b : 0 ≤ onReal .rom (gaussAt a1 a2 (-fraction e)) (flips D (fraction e)) := pr_nonneg ..
    exact (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).1 (b.trans a)
end Common.Ladder
