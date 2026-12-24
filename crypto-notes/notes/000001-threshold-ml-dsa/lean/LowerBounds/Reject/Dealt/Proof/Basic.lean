import LowerBounds.Reject.Dealt.Statement
import LowerBounds.Reject.Gauss.Main
import LowerBounds.Reject.Checked.Main
/-! # Material averages into the test

At fixed data, states, key part and response, the true density summed over the sight is the density of the averaged
test. Sum the simulation over the sight as well, and apply Minkowski's inequality in both directions. -/
noncomputable section
namespace LowerBounds.Reject.Dealt
open MeasureTheory ProbabilityTheory Real Function Common
open Gauss (hell sqrt_mix hell_comm)
open scoped ENNReal

theorem errorMixes_holds : ErrorMixes := by
  intro I _ μ f g hf hg ha
  have h1 := sqrt_mix μ hf hg
  have h2 := sqrt_mix μ hg hf
  simp only [hell_comm (g _)] at h2
  generalize ∫⁻ i, ENNReal.ofReal (f i) ∂μ = a at *
  generalize ∫⁻ i, ENNReal.ofReal (g i) ∂μ = b at *
  generalize ∫⁻ i, ENNReal.ofReal (hell (f i) (g i)) ∂μ = e at *
  rcases eq_or_ne e ⊤ with rfl | he
  · exact le_top
  have fin : ∀ c : ℝ≥0∞, c ≠ ⊤ → c ^ (1 / 2 : ℝ) ≠ ⊤ := fun c hc => ENNReal.rpow_ne_top_of_nonneg (by norm_num) hc
  have hb : b ≠ ⊤ := by
    rintro rfl
    rw [ENNReal.top_rpow_of_pos (by norm_num), top_le_iff] at h2
    exact ENNReal.add_ne_top.2 ⟨fin a ha, fin e he⟩ h2
  have r1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin b hb, fin e he⟩) h1
  have r2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin a ha, fin e he⟩) h2
  rw [ENNReal.toReal_add (fin _ ‹_›) (fin e he)] at r1 r2
  simp only [← ENNReal.toReal_rpow, ← sqrt_eq_rpow] at r1 r2
  rw [← ENNReal.ofReal_toReal he]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hell, ← sq_sqrt (ENNReal.toReal_nonneg (a := e))]
  exact sq_le_sq' (by linarith) (by linarith)

section
variable {D X W I : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace I] {m : Material D X W}
  {s : Sight D W I}

theorem ofReal_integral (hm : m.Ok) (d : D) (x : X) (ν : Measure W) [IsProbabilityMeasure ν] :
    ENNReal.ofReal (∫ w, m.test d (x, w) ∂ν) = ∫⁻ w, ENNReal.ofReal (m.test d (x, w)) ∂ν := by
  have h := hm d
  refine ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun w => (h.2.2 _).1)
  refine Integrable.of_bound (h.2.1.comp measurable_prodMk_left).aestronglyMeasurable 1 (ae_of_all _ fun w => ?_)
  rw [norm_of_nonneg (h.2.2 _).1]; exact (h.2.2 _).2

theorem mean_nonneg (hm : m.Ok) (d : D) (x : X) : 0 ≤ m.mean d x := integral_nonneg fun _ => ((hm d).2.2 _).1

theorem mean_le_one (hm : m.Ok) (d : D) (x : X) : m.mean d x ≤ 1 := by
  have := (hm d).1
  rw [← ENNReal.ofReal_le_one, Material.mean, ofReal_integral hm]
  exact (lintegral_mono fun w => ENNReal.ofReal_le_one.2 ((hm d).2.2 _).2).trans (by simp)

theorem measurable_mean (hm : m.Ok) (d : D) : Measurable (m.mean d) := by
  have := (hm d).1
  exact (hm d).2.1.stronglyMeasurable.integral_prod_right'.measurable

theorem lintegral_test (hm : m.Ok) (d : D) (μ : Measure X) :
    ∫⁻ p, ENNReal.ofReal (m.test d p) ∂μ.prod (m.dist d) = ∫⁻ x, ENNReal.ofReal (m.mean d x) ∂μ := by
  have := (hm d).1
  rw [lintegral_prod _ (hm d).2.1.ennreal_ofReal.aemeasurable]
  exact lintegral_congr fun x => (ofReal_integral hm d x _).symm

theorem measurable_rest (hm : m.Ok) (hs : s.Ok m) (d : D) (x : X) :
    Measurable fun i => ∫ w, m.test d (x, w) ∂s.rest d i := by
  have := (hs d).2.2.1
  have h : Measurable fun p : I × W => m.test d (x, p.2) := (hm d).2.1.comp (measurable_const.prodMk measurable_snd)
  exact (h.stronglyMeasurable.integral_kernel_prod_right' (κ := s.rest d)).measurable

/-- The densities of a pass with each sight sum to the mean chance of a pass. -/
theorem lintegral_passes (hm : m.Ok) (hs : s.Ok m) (d : D) (x : X) :
    ∫⁻ i, ENNReal.ofReal (s.passes m d i x) ∂s.base d = ENNReal.ofReal (m.mean d x) := by
  obtain ⟨-, h2, h3, h4⟩ := hs d
  have := (hm d).1
  have ht : Measurable fun w => ENNReal.ofReal (m.test d (x, w)) :=
    ((hm d).2.1.comp measurable_prodMk_left).ennreal_ofReal
  rw [Material.mean, ofReal_integral hm, ← h4, Measure.lintegral_bind (s.rest d).measurable.aemeasurable ht.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ h2.ennreal_ofReal (ht.lintegral_kernel (κ := s.rest d))]
  refine lintegral_congr fun i => ?_
  rw [Sight.passes, ENNReal.ofReal_mul' (integral_nonneg fun _ => ((hm d).2.2 _).1), ofReal_integral hm]
  rfl

/-- The step at one point: `c` is the density of the piece, and `g` the simulation as a function of the sight. -/
theorem point (hm : m.Ok) (hs : s.Ok m) (d : D) (x : X) {c : ℝ} (hc : 0 ≤ c) {g : I → ℝ} (hg : Measurable g) :
    ENNReal.ofReal (hell (c * m.mean d x) (∫⁻ i, ENNReal.ofReal (g i) ∂s.base d).toReal) ≤
      ∫⁻ i, ENNReal.ofReal (hell (c * s.passes m d i x) (g i)) ∂s.base d := by
  have e : ∫⁻ i, ENNReal.ofReal (c * s.passes m d i x) ∂s.base d = ENNReal.ofReal (c * m.mean d x) := by
    simp_rw [ENNReal.ofReal_mul hc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_passes hm hs]
  have h := errorMixes_holds I (s.base d) (fun i => c * s.passes m d i x) g
    (measurable_const.mul ((hs d).2.1.mul (measurable_rest hm hs d x))) hg (by rw [e]; exact ENNReal.ofReal_ne_top)
  rwa [e, ENNReal.toReal_ofReal (mul_nonneg hc (mean_nonneg hm d x))] at h

end

theorem mean_le_mean {D : Type} (p : PMF D) {f g : D → ℝ≥0∞} (h : ∀ d, f d ≤ g d) : mean p f ≤ mean p g :=
  ENNReal.tsum_le_tsum fun d => mul_le_mul_right (h d) _

theorem averages_holds : Averages := by
  intro T R n D W I _ _ M m s ε ⟨hm, hs, ha⟩
  have hp : ∀ B, pass M m B = M.pass B := fun B => by
    simp only [pass, Gauss.Model.pass, lintegral_test hm, ha]
  have key : ∀ j B (G : D → I × (Fin T → Gauss.State R n) × Gauss.Vec R n → ℝ), (∀ d, Measurable (G d)) →
      ∃ G' : D → (Fin T → Gauss.State R n) × Gauss.Vec R n → ℝ, (∀ d, Measurable (G' d)) ∧
        M.simError j B G' ≤ simError M m s j B G := fun j B G hG => by
    refine ⟨fun d p => (∫⁻ i, ENNReal.ofReal (G d (i, p)) ∂(s j).base d).toReal, fun d => ?_, ?_⟩
    · have := (hs j d).1
      exact (hG d).ennreal_ofReal.lintegral_prod_left'.ennreal_toReal
    · refine mean_le_mean _ fun d => lintegral_mono fun x => lintegral_mono fun u => lintegral_mono fun z => ?_
      simp only [Gauss.Model.passDensity, ha]
      exact point hm (hs j) d _ (M.pieceDensity_nonneg j _) ((hG d).comp measurable_prodMk_right)
  refine ⟨fun d => ?_, hp, fun hk j B hB hj => ?_, fun hk j => ?_⟩
  · rw [ha]; exact ⟨measurable_mean hm d, fun x => ⟨mean_nonneg hm d x, mean_le_one hm d x⟩⟩
  · obtain ⟨G, hG, h⟩ := hk j B hB hj
    obtain ⟨G', hG', h'⟩ := key j B G hG
    exact ⟨G', hG', h'.trans (by rwa [hp, hp] at h)⟩
  · obtain ⟨G, hG, h⟩ := hk j
    obtain ⟨G', hG', h'⟩ := key j _ G hG
    exact ⟨G', hG', h'.trans (by rwa [hp] at h)⟩

theorem lowerBound_holds : LowerBound := by
  intro T R n D W I _ _ M m s τ ε b₀ K κ w hok h1 h2 h3 h4 h5 h6 hk h7 h8 h9 h10 h11
  obtain ⟨ht, hp, hf, -⟩ := averages_holds T R n D W I M m s ε hok
  rw [hp]
  exact Gauss.lowerBound T R n D M τ ε b₀ K κ w ht h1 h2 h3 h4 h5 h6 (hf hk) h7 h8 h9 h10 h11

theorem checkedBound_holds : CheckedBound := by
  intro T R n D W I _ _ M m s τ ε b₀ K κ w k hok h1 h2 h3 h4 h5 h6 h7 hk h8 h9 h10 h11 h12
  obtain ⟨ht, hp, -, hf⟩ := averages_holds T R n D W I M m s ε hok
  rw [hp]
  exact Checked.lowerBound T R n D M τ ε b₀ K κ w k ht h1 h2 h3 h4 h5 h6 h7 (hf hk) h8 h9 h10 h11 h12

theorem Integers.averages_holds : Integers.Averages := by
  intro T R n D W I _ _ M m s ε hm hs ha
  have hp : ∀ B, Integers.pass M m B = M.pass B := fun B => by
    simp only [Integers.pass, Discrete.Model.pass, lintegral_test hm, ha]
  refine ⟨fun d x => ?_, hp, fun hk j B hB hj => ?_⟩
  · rw [ha]; exact ⟨mean_nonneg hm d x, mean_le_one hm d x⟩
  · obtain ⟨G, hG, h⟩ := hk j B hB hj
    rw [hp, hp] at h
    refine ⟨fun d x z => (∫⁻ i, ENNReal.ofReal (G d x z i) ∂(s j).base d).toReal, le_trans ?_ h⟩
    refine mean_le_mean _ fun d => lintegral_mono fun x => lintegral_mono fun u => ENNReal.tsum_le_tsum fun z => ?_
    simp only [Discrete.Model.passMass, ha]
    exact point hm (hs j) d _ measureReal_nonneg (hG d x z)

end LowerBounds.Reject.Dealt
