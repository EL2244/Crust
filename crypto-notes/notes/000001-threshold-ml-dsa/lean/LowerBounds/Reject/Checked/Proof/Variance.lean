import LowerBounds.Reject.Checked.Statement
/-! # The Efron-Stein inequality

A function of independent inputs that is close to a function free of input `j`, for each `j`, is close to a constant,
and the squared distances add up. -/
noncomputable section
namespace LowerBounds.Reject.Checked
open MeasureTheory Function
open scoped ENNReal

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

theorem integrable_bdd (μ : Measure X) [IsFiniteMeasure μ] {h : X → ℝ} (hm : Measurable h) {C : ℝ}
    (hb : ∀ x, |h x| ≤ C) : Integrable h μ := Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ hb)

theorem abs_sq_sub_le {a b B : ℝ} (ha : 0 ≤ a ∧ a ≤ B) (hb : 0 ≤ b ∧ b ≤ B) : |(a - b) ^ 2| ≤ B ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [ha.1, ha.2, hb.1, hb.2]

theorem sq_split (μ : Measure X) [IsProbabilityMeasure μ] {h : X → ℝ} (hm : Measurable h) {C : ℝ}
    (hb : ∀ x, |h x| ≤ C) (c : ℝ) :
    ∫ x, (h x - c) ^ 2 ∂μ = ∫ x, h x ^ 2 ∂μ - (∫ x, h x ∂μ) ^ 2 + (∫ x, h x ∂μ - c) ^ 2 := by
  have h1 := integrable_bdd μ hm hb
  have h2 : Integrable (fun x => h x ^ 2) μ := integrable_bdd μ (hm.pow_const 2) (C := C ^ 2) fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
  have : ∀ x, (h x - c) ^ 2 = h x ^ 2 - 2 * c * h x + c ^ 2 := fun x => by ring
  simp_rw [this]
  have h3 : Integrable (fun x => h x ^ 2 - 2 * c * h x) μ := h2.sub (h1.const_mul _)
  rw [integral_add h3 (integrable_const _), integral_sub h2 (h1.const_mul _),
    integral_const_mul, integral_const]
  simp; ring

theorem measurable_cons {T : ℕ} : Measurable fun p : U × (Fin T → U) => (Fin.cons p.1 p.2 : Fin (T + 1) → U) :=
  measurable_pi_iff.2 fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using measurable_fst
    · simp only [Fin.cons_succ]; fun_prop

theorem integral_cons {T : ℕ} (μ : Fin (T + 1) → Measure U) [∀ i, IsProbabilityMeasure (μ i)]
    {h : (Fin (T + 1) → U) → ℝ} (hm : Measurable h) {C : ℝ} (hb : ∀ x, |h x| ≤ C) :
    ∫ x, h x ∂Measure.pi μ = ∫ a, ∫ u, h (Fin.cons a u) ∂Measure.pi (fun i => μ i.succ) ∂μ 0 ∧
      Integrable (fun a => ∫ u, h (Fin.cons a u) ∂Measure.pi fun i => μ i.succ) (μ 0) := by
  have hi := integrable_bdd ((μ 0).prod (Measure.pi fun i => μ i.succ)) (hm.comp measurable_cons) fun _ => hb _
  refine ⟨?_, hi.integral_prod_left⟩
  rw [← ((measurePreserving_piFinSuccAbove μ 0).symm _).integral_comp']
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_zero,
    Fin.zero_succAbove, cast_eq]
  exact integral_prod _ hi

theorem efron_stein_bdd {B : ℝ} : ∀ {T : ℕ} (μ : Fin T → Measure U) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (Fin T → U) → ℝ) (g : Fin T → (Fin T → U) → ℝ), Measurable f → (∀ j, Measurable (g j)) →
    (∀ u, 0 ≤ f u ∧ f u ≤ B) → (∀ j u, 0 ≤ g j u ∧ g j u ≤ B) → (∀ j u a, g j (update u j a) = g j u) →
    ∃ c, (0 ≤ c ∧ c ≤ B) ∧ ∫ u, (f u - c) ^ 2 ∂Measure.pi μ ≤ ∫ u, ∑ j, (f u - g j u) ^ 2 ∂Measure.pi μ
  | 0, μ, _, f, g, _, _, hf, _, _ => ⟨f default, hf _, by simp [Subsingleton.elim _ (default : Fin 0 → U)]⟩
  | T + 1, μ, _, f, g, mf, mg, hf, hg, hu => by
    obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure (μ 0)
    set ν := Measure.pi fun i : Fin T => μ i.succ
    have mc : ∀ a : U, Measurable fun u : Fin T → U => (Fin.cons a u : Fin (T + 1) → U) := fun a =>
      measurable_cons.comp measurable_prodMk_left
    have ab : ∀ {x : ℝ}, 0 ≤ x ∧ x ≤ B → |x| ≤ B := fun h => by rw [abs_of_nonneg h.1]; exact h.2
    have g0 : ∀ a u, g 0 (Fin.cons a u) = g 0 (Fin.cons a₀ u) := fun a u => by
      rw [← hu 0 (Fin.cons a₀ u) a, Fin.update_cons_zero]
    have ig := integrable_bdd ν ((mg 0).comp (mc a₀)) fun u => ab (hg 0 _)
    set c := ∫ u, g 0 (Fin.cons a₀ u) ∂ν with hc
    have hcB : 0 ≤ c ∧ c ≤ B := ⟨integral_nonneg fun u => (hg 0 _).1,
      (integral_mono ig (integrable_const B) fun u => (hg 0 _).2).trans (by simp)⟩
    refine ⟨c, hcB, ?_⟩
    have sumb : ∀ {S : ℕ} (t : Fin S → ℝ), (∀ j, |t j| ≤ B ^ 2) → |∑ j, t j| ≤ ∑ _j : Fin S, B ^ 2 := fun t h =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h j)
    obtain ⟨e1, i1⟩ := integral_cons μ (h := fun u => (f u - c) ^ 2) (by fun_prop) fun u => abs_sq_sub_le (hf u) hcB
    obtain ⟨e2, i2⟩ := integral_cons μ (h := fun u => ∑ j, (f u - g j u) ^ 2) (by fun_prop)
      fun u => sumb _ fun j => abs_sq_sub_le (hf u) (hg j u)
    rw [e1, e2]
    refine integral_mono i1 i2 fun a => ?_
    have mfa : Measurable fun u => f (Fin.cons a u) := mf.comp (mc a)
    have mga : ∀ j, Measurable fun u => g j (Fin.cons a u) := fun j => (mg j).comp (mc a)
    obtain ⟨c', -, ih⟩ := efron_stein_bdd (fun i : Fin T => μ i.succ) (fun u => f (Fin.cons a u))
      (fun j u => g j.succ (Fin.cons a u)) mfa (fun j => mga _) (fun u => hf _) (fun j u => hg _ _)
      fun j u b => by simp only [Fin.cons_update, hu]
    have s1 := sq_split ν mfa (fun u => ab (hf _)) c
    have s2 := sq_split ν mfa (fun u => ab (hf _)) c'
    have s3 := sq_split ν (h := fun u => f (Fin.cons a u) - g 0 (Fin.cons a u)) (mfa.sub (mga 0)) (C := B)
      (fun u => by rw [abs_le]; constructor <;> linarith [(hf (Fin.cons a u)).1, (hf (Fin.cons a u)).2,
        (hg 0 (Fin.cons a u)).1, (hg 0 (Fin.cons a u)).2]) (∫ u, f (Fin.cons a u) - g 0 (Fin.cons a u) ∂ν)
    have s4 : 0 ≤ ∫ u, (f (Fin.cons a u) - g 0 (Fin.cons a u) -
        ∫ u, f (Fin.cons a u) - g 0 (Fin.cons a u) ∂ν) ^ 2 ∂ν := integral_nonneg fun u => sq_nonneg _
    have s5 : ∫ u, f (Fin.cons a u) - g 0 (Fin.cons a u) ∂ν = ∫ u, f (Fin.cons a u) ∂ν - c := by
      simp_rw [g0 a]
      exact integral_sub (integrable_bdd ν mfa fun u => ab (hf _)) ig
    simp only [Fin.sum_univ_succ]
    rw [integral_add (integrable_bdd ν (by fun_prop) fun u => abs_sq_sub_le (hf _) (hg 0 _))
      (integrable_bdd ν (by fun_prop) fun u => sumb _ fun j => abs_sq_sub_le (hf _) (hg _ _))]
    rw [s3, s5] at s4
    nlinarith [sq_nonneg (∫ u, f (Fin.cons a u) ∂ν - c')]

/-- The inequality for a bounded `f ≥ 0` and any measurable `g j` free of input `j`. -/
theorem efron_stein {T : ℕ} (μ : Fin T → Measure U) [∀ i, IsProbabilityMeasure (μ i)] {B : ℝ}
    {f : (Fin T → U) → ℝ} {g : Fin T → (Fin T → U) → ℝ} (mf : Measurable f) (mg : ∀ j, Measurable (g j))
    (hf : ∀ u, 0 ≤ f u ∧ f u ≤ B) (hu : ∀ j u a, g j (update u j a) = g j u) :
    ∃ c, 0 ≤ c ∧ ∫⁻ u, ENNReal.ofReal ((f u - c) ^ 2) ∂Measure.pi μ ≤
      ∑ j, ∫⁻ u, ENNReal.ofReal ((f u - g j u) ^ 2) ∂Measure.pi μ := by
  obtain ⟨u₀⟩ := nonempty_of_isProbabilityMeasure (Measure.pi μ)
  have hB : 0 ≤ B := (hf u₀).1.trans (hf u₀).2
  have hg : ∀ j u, 0 ≤ max 0 (min B (g j u)) ∧ max 0 (min B (g j u)) ≤ B := fun j u =>
    ⟨le_max_left _ _, max_le hB (min_le_left _ _)⟩
  obtain ⟨c, hc, h⟩ := efron_stein_bdd μ f (fun j u => max 0 (min B (g j u))) mf (fun j => by fun_prop) hf hg
    fun j u a => by simp only [hu]
  refine ⟨c, hc.1, ?_⟩
  have i2 : Integrable (fun u => ∑ j, (f u - max 0 (min B (g j u))) ^ 2) (Measure.pi μ) :=
    integrable_finsetSum _ fun j _ => integrable_bdd _ (by fun_prop) fun u => abs_sq_sub_le (hf u) (hg j u)
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_bdd _ (by fun_prop) fun u => abs_sq_sub_le (hf u) hc)
    (ae_of_all _ fun u => sq_nonneg _), ← lintegral_finsetSum _ fun j _ => by fun_prop]
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun u => Finset.sum_nonneg fun j _ => sq_nonneg _)]
  refine lintegral_mono fun u => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _]
  refine Finset.sum_le_sum fun j _ => ENNReal.ofReal_le_ofReal ?_
  have h0 := (hf u).1
  have h1 := (hf u).2
  rcases le_total (g j u) 0 with h2 | h2
  · rw [max_eq_left ((min_le_right _ _).trans h2)]; nlinarith
  rcases le_total (g j u) B with h3 | h3
  · rw [min_eq_right h3, max_eq_right h2]
  · rw [min_eq_left h3, max_eq_right hB]; nlinarith

end LowerBounds.Reject.Checked
