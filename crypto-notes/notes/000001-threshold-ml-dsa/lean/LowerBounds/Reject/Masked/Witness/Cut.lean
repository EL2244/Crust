import LowerBounds.Reject.Masked.Witness.Near
/-! # The cut test on a sharing with parts -/
noncomputable section
namespace LowerBounds.Reject.Masked.Witness
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Gauss (Vec hell)
open scoped ENNReal NNReal

/-- Parts of the key for the signers: they sum to `a`, and the part of `h` is orthogonal to `ψ_J` unless `J` misses `h`. -/
def Parts {T M : ℕ} {ι : Type} (a : Fin M → ℝ) (miss : ι → Finset (Fin T)) (lack : ι → Fin M → ℝ)
    (v : Fin T → Fin M → ℝ) : Prop :=
  ∑ h, v h = a ∧ ∀ J h, h ∉ miss J → v h ⬝ᵥ lack J = 0

/-- For a ratio of mean 1, a cut at a low level errs little against what it keeps. -/
theorem exists_level {X : Type} [MeasurableSpace X] (P : Measure X) {f : X → ℝ≥0} (hf : Measurable f)
    (h1 : ∫⁻ x, f x ∂P = 1) {ε : ℝ} (hε : 0 < ε) : ∃ g : ℝ≥0, 0 < ∫⁻ x, (min 1 (g * f x) : ℝ≥0) ∂P ∧
      ∫⁻ x, ENNReal.ofReal (hell (min 1 (g * f x) : ℝ≥0) (g * f x : ℝ≥0)) ∂P ≤
        ENNReal.ofReal ε * ∫⁻ x, (min 1 (g * f x) : ℝ≥0) ∂P := by
  let t : ℕ → X → ℝ≥0∞ := fun k x => if (k + 1 : ℝ≥0) < f x then f x else 0
  have tm : ∀ k, Measurable (t k) := fun k =>
    Measurable.ite (measurableSet_lt measurable_const hf) hf.coe_nnreal_ennreal measurable_const
  have lim : Filter.Tendsto (fun k => ∫⁻ x, t k x ∂P) Filter.atTop (nhds (∫⁻ _, 0 ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun x => f x) tm
      (fun k => ae_of_all _ fun x => by simp only [t]; split_ifs <;> simp) (by simp [h1]) (ae_of_all _ fun x => ?_)
    obtain ⟨k, hk⟩ := exists_nat_ge (f x)
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨k, fun m hm => (if_neg (not_lt.2 (hk.trans ?_))).symm⟩)
    exact_mod_cast Nat.le_succ_of_le hm
  let e : ℝ≥0 := ε.toNNReal
  have he : 0 < e := Real.toNNReal_pos.2 hε
  rw [lintegral_zero] at lim
  obtain ⟨k, hk⟩ := (lim.eventually_le_const (show (0 : ℝ≥0∞) < (e / (1 + e) : ℝ≥0) by
    exact_mod_cast div_pos he (by positivity))).exists
  let g : ℝ≥0 := 1 / (k + 1)
  have hg : 0 < g := by positivity
  have big : ∀ x, ¬(k + 1 : ℝ≥0) < f x → min 1 (g * f x) = g * f x := fun x hx =>
    min_eq_right (by rw [show g = (k + 1 : ℝ≥0)⁻¹ from one_div _, inv_mul_le_iff₀ (by positivity), mul_one]; exact not_lt.1 hx)
  have err : ∫⁻ x, (g : ℝ≥0∞) * t k x ∂P ≤ (g * (e / (1 + e)) : ℝ≥0) := by
    rw [lintegral_const_mul _ (tm k), ENNReal.coe_mul]; exact mul_le_mul_right hk _
  have keep : ((g * (1 / (1 + e)) : ℝ≥0) : ℝ≥0∞) ≤ ∫⁻ x, (min 1 (g * f x) : ℝ≥0) ∂P := by
    refine ENNReal.le_of_add_le_add_right (a := (g * (e / (1 + e)) : ℝ≥0)) ENNReal.coe_ne_top ?_
    rw [← ENNReal.coe_add, show g * (1 / (1 + e)) + g * (e / (1 + e)) = g by field_simp]
    calc (g : ℝ≥0∞) = ∫⁻ x, g * f x ∂P := by rw [lintegral_const_mul _ hf.coe_nnreal_ennreal, h1, mul_one]
      _ ≤ ∫⁻ x, (min 1 (g * f x) : ℝ≥0) + g * t k x ∂P := lintegral_mono fun x => by
          simp only [t]; split_ifs with hx
          · exact le_add_self
          · rw [big x hx]; simp
      _ ≤ _ := by rw [lintegral_add_right _ ((tm k).const_mul _)]; exact add_le_add_right err _
  refine ⟨g, lt_of_lt_of_le (by exact_mod_cast mul_pos hg (by positivity)) keep,
    (lintegral_mono fun x => ?_).trans (err.trans (le_trans (le_of_eq ?_) (mul_le_mul_right keep _)))⟩
  · simp only [t]; split_ifs with hx
    · rw [← ENNReal.coe_mul, ENNReal.ofReal_le_coe]
      have h0 : √((min 1 (g * f x) : ℝ≥0) : ℝ) ≤ √((g * f x : ℝ≥0) : ℝ) := sqrt_le_sqrt (NNReal.coe_le_coe.2 (min_le_right _ _))
      have h2 := sq_sqrt (g * f x).coe_nonneg
      unfold hell
      nlinarith [sqrt_nonneg ((min 1 (g * f x) : ℝ≥0) : ℝ)]
    · simp [big x hx, hell]
  · rw [show ENNReal.ofReal ε = e from rfl, ← ENNReal.coe_mul]; congr 1; ring

/-- The test that passes with chance `min 1 (g Λ)`. -/
def cutTest {T R n M : ℕ} {D : Type} [MeasurableSpace D] (S : Model T R n M D) (v : Fin T → Fin M → ℝ) (g : ℝ≥0) :
    Model T R n M D := { S with acc := fun d E y => min 1 (g * tilt S v d E y) }

theorem cutTest_ok {T R n M : ℕ} {D : Type} [MeasurableSpace D] {S : Model T R n M D} {τ : ℝ} (hS : S.Ok τ)
    (v : Fin T → Fin M → ℝ) (g : ℝ≥0) : (cutTest S v g).Ok τ :=
  ⟨hS.1, hS.2.1, measurable_const.min ((measurable_tilt hS v).const_mul g), fun _ _ _ => min_le_left _ _, hS.2.2.2.2⟩

/-- **Witness.** On a sharing with parts, for any data, widths, deviations and error, some test is key-free against all
coalitions and passes with a positive chance. -/
theorem witness_cut (T R n M : ℕ) (D ι : Type) [MeasurableSpace D] (S : Model T R n M D) (miss : ι → Finset (Fin T))
    (lack : ι → Fin M → ℝ) (v : Fin T → Fin M → ℝ) (τ ε : ℝ) (hS : S.Ok τ) (hm : ∀ J, (miss J).Nonempty)
    (hv : Parts S.key miss lack v) (hε : 0 < ε) :
    ∃ acc, Model.Ok { S with acc := acc } τ ∧ KeyFree { S with acc := acc } miss lack ε ∧
      0 < Model.pass { S with acc := acc } := by
  have := hS.1
  have three : ∀ {F : D × (Fin M → Vec R n) × (Fin T → Vec R n) → ℝ≥0∞}, Measurable F →
      ∫⁻ p, F p ∂S.data.prod (S.hidden.prod S.pieces) = ∫⁻ d, ∫⁻ E, ∫⁻ y, F (d, E, y) ∂S.pieces ∂S.hidden ∂S.data :=
    fun hF => by
      rw [lintegral_prod _ hF.aemeasurable]
      exact lintegral_congr fun d => lintegral_prod _ (hF.comp measurable_prodMk_left).aemeasurable
  have ht := measurable_tilt hS v
  obtain ⟨g, h1, h2⟩ := exists_level (S.data.prod (S.hidden.prod S.pieces)) ht
    (by rw [three ht.coe_nnreal_ennreal]; simp [tilt_mean hS]) hε
  have hc := (measurable_const (a := (1 : ℝ≥0))).min (ht.const_mul g)
  rw [three hc.coe_nnreal_ennreal] at h1 h2
  rw [three (Gauss.measurable_hell hc.coe_nnreal_real (ht.const_mul g).coe_nnreal_real)] at h2
  refine ⟨(cutTest S v g).acc, cutTest_ok hS v g, fun J => ?_, h1⟩
  obtain ⟨G, hG, h⟩ := near (cutTest_ok hS v g) (hm J) hv.1 (hv.2 J) g
  exact ⟨G, hG, h.trans h2⟩

end LowerBounds.Reject.Masked.Witness
