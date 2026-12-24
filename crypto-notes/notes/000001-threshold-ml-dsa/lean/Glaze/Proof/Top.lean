import Glaze.Statement.Forced

/-! # Glaze, lemma 3: the score is linear in the radius, and the top of the range is the worst (Jensen) -/
noncomputable section
namespace Glaze
open MeasureTheory ProbabilityTheory Real

theorem relation : Relation := by
  intro B ε β ρ lo hi ξ s hβ hlo hlr hrh hs
  rw [abs_le] at hs
  have up : ρ * ξ ≤ excess lo hi ξ := by
    unfold excess
    rcases le_total 0 ξ with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; nlinarith
    · rw [max_eq_right h, max_eq_left (by linarith)]; nlinarith
  have down : -excess lo hi (-ξ) ≤ ρ * ξ := by
    unfold excess
    rw [neg_neg]
    rcases le_total 0 ξ with h | h
    · rw [max_eq_right (by linarith : -ξ ≤ 0), max_eq_left h]; nlinarith
    · rw [max_eq_left (by linarith : 0 ≤ -ξ), max_eq_right h]; nlinarith
  have u2 := mul_le_mul_of_nonneg_left up hβ
  have d2 := mul_le_mul_of_nonneg_left down hβ
  constructor <;> nlinarith

lemma continuous_of_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) : Continuous f := by
  have := hf.continuousOn_interior
  rw [interior_univ] at this
  exact continuousOn_univ.mp this

/-- A continuous function of a bounded measurable function is integrable on a finite measure. -/
lemma integrable_comp_bdd {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν] {f : ℝ → ℝ}
    (hf : Continuous f) {g : X → ℝ} (hg : Measurable g) {R : ℝ} (hR : ∀ᵐ x ∂ν, |g x| ≤ R) :
    Integrable (fun x => f (g x)) ν := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound (hf.measurable.comp hg).aestronglyMeasurable M ?_
  filter_upwards [hR] with x hx
  exact hM _ (abs_le.mp hx)

lemma integrable_of_bdd {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {g : X → ℝ} (hg : Measurable g) {R : ℝ} (hR : ∀ᵐ x ∂ν, |g x| ≤ R) : Integrable g ν :=
  Integrable.of_bound hg.aestronglyMeasurable R (by filter_upwards [hR] with x hx; simpa using hx)

/-- One weight to the top: `E f(A + β Y) ≤ E f(A + β_max Y)` for `0 ≤ β ≤ β_max`, when `E Y ≥ 0`. -/
lemma one_top {μ : Measure ℝ} [IsProbabilityMeasure μ] {b βmax β A : ℝ} {f : ℝ → ℝ}
    (hb : ∀ᵐ y ∂μ, |y| ≤ b) (hmean : 0 ≤ ∫ y, y ∂μ) (hβ : 0 ≤ β) (hβm : β ≤ βmax)
    (hf : ConvexOn ℝ Set.univ f) (hmono : Monotone f) :
    ∫ y, f (A + β * y) ∂μ ≤ ∫ y, f (A + βmax * y) ∂μ := by
  have hfc := continuous_of_convexOn hf
  have hlin : ∀ γ : ℝ, Measurable fun y : ℝ => A + γ * y := fun γ => by fun_prop
  have hbd : ∀ γ : ℝ, ∀ᵐ y ∂μ, |A + γ * y| ≤ |A| + |γ| * b := fun γ => by
    filter_upwards [hb] with y hy
    calc |A + γ * y| ≤ |A| + |γ * y| := abs_add_le _ _
      _ ≤ |A| + |γ| * b := by rw [abs_mul]; gcongr
  have hint : ∀ γ : ℝ, Integrable (fun y => f (A + γ * y)) μ := fun γ =>
    integrable_comp_bdd hfc (hlin γ) (hbd γ)
  have hy : Integrable (fun y : ℝ => y) μ := integrable_of_bdd measurable_id hb
  set I := ∫ y, f (A + βmax * y) ∂μ
  -- Jensen and monotonicity: `f(A) ≤ I`
  have hjensen : f (A + βmax * ∫ y, y ∂μ) ≤ I := by
    have := hf.map_integral_le (μ := μ) (f := fun y => A + βmax * y) hfc.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => trivial) (integrable_of_bdd (hlin βmax) (hbd βmax)) (hint βmax)
    rw [integral_add (integrable_const _) (hy.const_mul _), integral_const, integral_const_mul] at this
    simpa using this
  have hA : f A ≤ I := (hmono (by nlinarith [hβ.trans hβm])).trans hjensen
  rcases eq_or_lt_of_le (hβ.trans hβm) with h0 | hpos
  · have hb0 : β = 0 := le_antisymm (h0 ▸ hβm) hβ
    show ∫ y, f (A + β * y) ∂μ ≤ ∫ y, f (A + βmax * y) ∂μ
    rw [hb0, ← h0]
  set t := β / βmax
  have ht0 : 0 ≤ t := div_nonneg hβ hpos.le
  have ht1 : t ≤ 1 := (div_le_one hpos).mpr hβm
  have hpt : ∀ y, f (A + β * y) ≤ (1 - t) * f A + t * f (A + βmax * y) := by
    intro y
    have := hf.2 (Set.mem_univ A) (Set.mem_univ (A + βmax * y)) (by linarith : 0 ≤ 1 - t) ht0 (by ring)
    have e : A + β * y = (1 - t) • A + t • (A + βmax * y) := by
      rw [smul_eq_mul, smul_eq_mul]
      show A + β * y = (1 - β / βmax) * A + β / βmax * (A + βmax * y)
      field_simp; ring
    rw [e]; simpa only [smul_eq_mul] using this
  calc ∫ y, f (A + β * y) ∂μ ≤ ∫ y, ((1 - t) * f A + t * f (A + βmax * y)) ∂μ :=
        integral_mono (hint β) ((integrable_const _).add ((hint βmax).const_mul _)) hpt
    _ = (1 - t) * f A + t * I := by
        rw [integral_add (integrable_const _) ((hint βmax).const_mul _), integral_const, integral_const_mul]
        simp only [probReal_univ, smul_eq_mul, one_mul]; rfl
    _ ≤ (1 - t) * I + t * I := by gcongr
    _ = I := by ring

theorem topRadius : TopRadius := by
  intro m
  induction m with
  | zero => intro μ _ c β βmax b f _ _ _ _ _; simp
  | succ m ih =>
    intro μ _ c β βmax b f hb hmean hβ hf hmono
    have hfc := continuous_of_convexOn hf
    have e := measurePreserving_piFinSuccAbove μ 0
    -- both sides over the product of the first coordinate and the rest
    have hsplit : ∀ γ : Fin (m + 1) → ℝ, ∫ y, f (∑ i, (c i + γ i * y i)) ∂Measure.pi μ =
        ∫ p, f ((c 0 + γ 0 * p.1) + ∑ j : Fin m, (c j.succ + γ j.succ * p.2 j))
          ∂((μ 0).prod (Measure.pi fun j : Fin m => μ (Fin.succ j))) := by
      intro γ
      rw [← e.symm.integral_comp']
      congr 1
      funext p
      congr 1
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
        Fin.sum_univ_succ, Fin.insertNth_zero', Fin.cons_zero, Fin.cons_succ]
    -- the a.e. bounds
    have hb0 : ∀ᵐ p ∂((μ 0).prod (Measure.pi fun j : Fin m => μ (Fin.succ j))), |p.1| ≤ b :=
      Measure.quasiMeasurePreserving_fst.ae (hb 0)
    have hbrest : ∀ᵐ p ∂((μ 0).prod (Measure.pi fun j : Fin m => μ (Fin.succ j))), ∀ j, |p.2 j| ≤ b := by
      have : ∀ᵐ z ∂(Measure.pi fun j : Fin m => μ (Fin.succ j)), ∀ j, |z j| ≤ b :=
        Measure.ae_pi_le_pi (Filter.eventually_pi fun j => hb (Fin.succ j))
      exact Measure.quasiMeasurePreserving_snd.ae this
    have hint : ∀ γ : Fin (m + 1) → ℝ, Integrable
        (fun p : ℝ × (Fin m → ℝ) => f ((c 0 + γ 0 * p.1) + ∑ j : Fin m, (c j.succ + γ j.succ * p.2 j)))
        ((μ 0).prod (Measure.pi fun j : Fin m => μ (Fin.succ j))) := by
      intro γ
      refine integrable_comp_bdd hfc (by fun_prop) (R := (|c 0| + |γ 0| * b) + ∑ j : Fin m, (|c j.succ| + |γ j.succ| * b)) ?_
      filter_upwards [hb0, hbrest] with p h1 h2
      refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => ?_)))
      · exact (abs_add_le _ _).trans (add_le_add le_rfl (by rw [abs_mul]; gcongr))
      · exact (abs_add_le _ _).trans (add_le_add le_rfl (by rw [abs_mul]; gcongr; exact h2 j))
    let top : Fin (m + 1) → ℝ := fun _ => βmax
    let mid : Fin (m + 1) → ℝ := Fin.cons (β 0) fun _ => βmax
    rw [show (fun y : Fin (m + 1) → ℝ => f (∑ i, (c i + βmax * y i))) =
      fun y => f (∑ i, (c i + top i * y i)) from rfl, hsplit β, hsplit top]
    calc ∫ p, f ((c 0 + β 0 * p.1) + ∑ j : Fin m, (c j.succ + β j.succ * p.2 j))
          ∂((μ 0).prod (Measure.pi fun j : Fin m => μ (Fin.succ j)))
        ≤ ∫ p, f ((c 0 + mid 0 * p.1) + ∑ j : Fin m, (c j.succ + mid j.succ * p.2 j))
          ∂((μ 0).prod (Measure.pi fun j : Fin m => μ (Fin.succ j))) := by
          rw [integral_prod _ (hint β), integral_prod _ (hint mid)]
          refine integral_mono (hint β).integral_prod_left (hint mid).integral_prod_left fun x => ?_
          simp only [mid, Fin.cons_zero, Fin.cons_succ]
          have hconv : ConvexOn ℝ Set.univ (fun s => f (c 0 + β 0 * x + s)) := by
            simpa [Function.comp_def] using hf.translate_right (c 0 + β 0 * x)
          exact ih (fun j => μ (Fin.succ j)) (fun j => c j.succ) (fun j => β j.succ) βmax b
            (fun s => f (c 0 + β 0 * x + s)) (fun j => hb _) (fun j => hmean _) (fun j => hβ _)
            hconv (fun s t hst => hmono (by linarith))
      _ ≤ ∫ p, f ((c 0 + top 0 * p.1) + ∑ j : Fin m, (c j.succ + top j.succ * p.2 j))
          ∂((μ 0).prod (Measure.pi fun j : Fin m => μ (Fin.succ j))) := by
          rw [integral_prod_symm _ (hint mid), integral_prod_symm _ (hint top)]
          refine integral_mono (hint mid).integral_prod_right (hint top).integral_prod_right fun z => ?_
          simp only [mid, top, Fin.cons_zero, Fin.cons_succ]
          have := one_top (μ := μ 0) (A := c 0 + ∑ j : Fin m, (c j.succ + βmax * z j)) (hb 0) (hmean 0)
            (hβ 0).1 (hβ 0).2 hf hmono
          have e1 : ∀ γ : ℝ, (fun x : ℝ => f (c 0 + γ * x + ∑ j : Fin m, (c j.succ + βmax * z j))) =
              fun x => f (c 0 + ∑ j : Fin m, (c j.succ + βmax * z j) + γ * x) :=
            fun γ => funext fun x => congrArg f (by ring)
          rw [e1, e1]
          exact this

end Glaze
