import RimeCapped.Proof.Copy.Noised
/-! # From laws on each part to laws on both parts, and one cell of the tape -/
noncomputable section
namespace RimeCapped
open Function MeasureTheory Common
open scoped ENNReal

section
variable {A B A' B' Z W : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace A'] [MeasurableSpace B']
  [MeasurableSpace Z] [MeasurableSpace W]
/-- Two laws with weights multiply. -/
theorem lift_prod {μ : Measure A} {ν : Measure B} {μ' : Measure A'} {ν' : Measure B'} [SFinite μ] [SFinite ν] [SFinite μ'] [SFinite ν']
    {w₁ : A → ℝ≥0∞} {f₁ : A → Z} {g₁ : A' → Z} {w₂ : B → ℝ≥0∞} {f₂ : B → W} {g₂ : B' → W} {c₁ c₂ : ℝ≥0∞}
    (hg₁ : Measurable g₁) (hw₂ : Measurable w₂) (hf₂ : Measurable f₂) (hg₂ : Measurable g₂)
    (h₁ : ∀ G, Measurable G → ∫⁻ a, w₁ a * G (f₁ a) ∂μ = c₁ * ∫⁻ a, G (g₁ a) ∂μ')
    (h₂ : ∀ G, Measurable G → ∫⁻ b, w₂ b * G (f₂ b) ∂ν = c₂ * ∫⁻ b, G (g₂ b) ∂ν') {G : Z × W → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ a, ∫⁻ b, w₁ a * w₂ b * G (f₁ a, f₂ b) ∂ν ∂μ = c₁ * c₂ * ∫⁻ a, ∫⁻ b, G (g₁ a, g₂ b) ∂ν' ∂μ' := by
  have m : Measurable fun z => ∫⁻ b, G (z, g₂ b) ∂ν' :=
    (hG.comp (measurable_fst.prodMk (hg₂.comp measurable_snd))).lintegral_prod_right'
  have e (a : A) : ∫⁻ b, w₁ a * w₂ b * G (f₁ a, f₂ b) ∂ν = w₁ a * (c₂ * ∫⁻ b, G (f₁ a, g₂ b) ∂ν') := by
    simp only [mul_assoc]
    rw [lintegral_const_mul (f := fun b => w₂ b * G (f₁ a, f₂ b)) _ (hw₂.mul (hG.comp (measurable_const.prodMk hf₂))),
      h₂ (fun y => G (f₁ a, y)) (hG.comp measurable_prodMk_left)]
  simp only [e]
  rw [h₁ (fun z => c₂ * ∫⁻ b, G (z, g₂ b) ∂ν') (m.const_mul _),
    lintegral_const_mul (f := fun a => ∫⁻ b, G (g₁ a, g₂ b) ∂ν') _ (m.comp hg₁), mul_assoc]
/-- Two cells with two parts each may be read part by part. -/
theorem lintegral_parts (μ : Measure A) (ν : Measure B) (μ' : Measure A') (ν' : Measure B') [SFinite μ] [SFinite ν] [SFinite μ']
    [SFinite ν'] {H : (A × A') × B × B' → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ξ, ∫⁻ ω, H ((ξ.1, ω.1), ξ.2, ω.2) ∂μ'.prod ν' ∂μ.prod ν = ∫⁻ a, ∫⁻ b, H (a, b) ∂ν.prod ν' ∂μ.prod μ' := by
  have m₁ : Measurable fun v : (A × B) × A' × B' => H ((v.1.1, v.2.1), v.1.2, v.2.2) := hH.comp (by fun_prop)
  rw [lintegral_prod _ m₁.lintegral_prod_right'.aemeasurable, lintegral_prod _ hH.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun a => ?_
  have m₂ : Measurable fun v : (B × A') × B' => H ((a, v.1.2), v.1.1, v.2) := hH.comp (by fun_prop)
  have e (b : B) : ∫⁻ ω, H ((a, ω.1), b, ω.2) ∂μ'.prod ν' = ∫⁻ a', ∫⁻ b', H ((a, a'), b, b') ∂ν' ∂μ' :=
    lintegral_prod _ (hH.comp (by fun_prop)).aemeasurable
  simp only [e]
  rw [lintegral_lintegral_swap (f := fun b a' => ∫⁻ b', H ((a, a'), b, b') ∂ν') m₂.lintegral_prod_right'.aemeasurable]
  exact lintegral_congr fun a' => (lintegral_prod (fun v : B × B' => H ((a, a'), v)) (hH.comp (by fun_prop)).aemeasurable).symm

variable {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {w₁ : A → A → ℝ≥0∞} {f₁ : A → A → Z} {w₂ : B → B → ℝ≥0∞} {f₂ : B → B → W} {c₁ c₂ : ℝ≥0∞} {G : Z × W → ℝ≥0∞}
/-- A law from two cells to two cells on each part gives the law on both parts. -/
theorem lift_two {g₁ : A → A → Z} {g₂ : B → B → W} (hw₁ : Measurable (uncurry w₁)) (hf₁ : Measurable (uncurry f₁))
    (hg₁ : Measurable (uncurry g₁)) (hw₂ : Measurable (uncurry w₂)) (hf₂ : Measurable (uncurry f₂)) (hg₂ : Measurable (uncurry g₂))
    (h₁ : ∀ G, Measurable G → ∫⁻ ξ, ∫⁻ ω, w₁ ξ ω * G (f₁ ξ ω) ∂μ ∂μ = c₁ * ∫⁻ ξ, ∫⁻ ω, G (g₁ ξ ω) ∂μ ∂μ)
    (h₂ : ∀ G, Measurable G → ∫⁻ ξ, ∫⁻ ω, w₂ ξ ω * G (f₂ ξ ω) ∂ν ∂ν = c₂ * ∫⁻ ξ, ∫⁻ ω, G (g₂ ξ ω) ∂ν ∂ν) (hG : Measurable G) :
    ∫⁻ ξ, ∫⁻ ω, w₁ ξ.1 ω.1 * w₂ ξ.2 ω.2 * G (f₁ ξ.1 ω.1, f₂ ξ.2 ω.2) ∂μ.prod ν ∂μ.prod ν =
      c₁ * c₂ * ∫⁻ ξ, ∫⁻ ω, G (g₁ ξ.1 ω.1, g₂ ξ.2 ω.2) ∂μ.prod ν ∂μ.prod ν := by
  have l := lintegral_parts μ ν μ ν (H := fun v => uncurry w₁ v.1 * uncurry w₂ v.2 * G (uncurry f₁ v.1, uncurry f₂ v.2))
    (((hw₁.comp measurable_fst).mul (hw₂.comp measurable_snd)).mul
      (hG.comp ((hf₁.comp measurable_fst).prodMk (hf₂.comp measurable_snd))))
  have r := lintegral_parts μ ν μ ν (H := fun v => G (uncurry g₁ v.1, uncurry g₂ v.2))
    (hG.comp ((hg₁.comp measurable_fst).prodMk (hg₂.comp measurable_snd)))
  refine l.trans (Eq.trans ?_ (congrArg (c₁ * c₂ * ·) r.symm))
  refine lift_prod hg₁ hw₂ hf₂ hg₂ (fun G hG => ?_) (fun G hG => ?_) hG
  · exact (lintegral_prod _ (hw₁.mul (hG.comp hf₁)).aemeasurable).trans
      ((h₁ G hG).trans (congrArg (c₁ * ·) (lintegral_prod _ (hG.comp hg₁).aemeasurable).symm))
  · exact (lintegral_prod _ (hw₂.mul (hG.comp hf₂)).aemeasurable).trans
      ((h₂ G hG).trans (congrArg (c₂ * ·) (lintegral_prod _ (hG.comp hg₂).aemeasurable).symm))
/-- The same from two cells to one. -/
theorem lift_one {g₁ : A → Z} {g₂ : B → W} (hw₁ : Measurable (uncurry w₁)) (hf₁ : Measurable (uncurry f₁))
    (hg₁ : Measurable g₁) (hw₂ : Measurable (uncurry w₂)) (hf₂ : Measurable (uncurry f₂)) (hg₂ : Measurable g₂)
    (h₁ : ∀ G, Measurable G → ∫⁻ ξ, ∫⁻ ω, w₁ ξ ω * G (f₁ ξ ω) ∂μ ∂μ = c₁ * ∫⁻ ξ, G (g₁ ξ) ∂μ)
    (h₂ : ∀ G, Measurable G → ∫⁻ ξ, ∫⁻ ω, w₂ ξ ω * G (f₂ ξ ω) ∂ν ∂ν = c₂ * ∫⁻ ξ, G (g₂ ξ) ∂ν) (hG : Measurable G) :
    ∫⁻ ξ, ∫⁻ ω, w₁ ξ.1 ω.1 * w₂ ξ.2 ω.2 * G (f₁ ξ.1 ω.1, f₂ ξ.2 ω.2) ∂μ.prod ν ∂μ.prod ν =
      c₁ * c₂ * ∫⁻ ξ, G (g₁ ξ.1, g₂ ξ.2) ∂μ.prod ν := by
  have := lift_two (μ := μ) (ν := ν) (c₁ := c₁) (c₂ := c₂) (g₁ := fun ξ _ => g₁ ξ) (g₂ := fun ξ _ => g₂ ξ) hw₁ hf₁
    (hg₁.comp measurable_fst) hw₂ hf₂ (hg₂.comp measurable_fst) (by simpa using h₁) (by simpa using h₂) hG
  simpa using this
end

/-- One coordinate of independent draws may be drawn anew. -/
theorem map_update {ι X : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace X] (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) : ((Measure.pi μ).prod (μ i)).map (fun v => update v.1 i v.2) = Measure.pi μ := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have e : (fun v : (ι → X) × X => update v.1 i v.2) ⁻¹' Set.univ.pi s = Set.univ.pi (update s i Set.univ) ×ˢ s i := by
    ext v
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    refine ⟨fun h => ⟨fun j => ?_, by simpa using h i⟩, fun h j => ?_⟩
    · by_cases c : j = i
      · simp [c]
      · simpa [c] using h j
    · by_cases c : j = i
      · simpa [c] using h.2
      · simpa [c] using h.1 j
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs), e, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ (fun j => μ j (s j)) (Finset.mem_univ i),
    update_self, measure_univ, one_mul, mul_comm]
  exact congrArg _ (Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)])
/-- One cell of the tape may be drawn anew. -/
theorem lintegral_cell {ρ : Row} (i : Bool × Fin ρ.Qa) {G : Tape ρ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G ω ∂tapes ρ = ∫⁻ ω, ∫⁻ a, G (update ω i a) ∂standard ∂tapes ρ := by
  have m : Measurable fun v : Tape ρ × Centre => update v.1 i v.2 := measurable_update'
  rw [← lintegral_prod (fun v : Tape ρ × Centre => G (update v.1 i v.2)) (hG.comp m).aemeasurable, ← lintegral_map hG m, tapes,
    map_update fun _ => standard]
end RimeCapped
