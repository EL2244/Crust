import MomentMatching.Proof.MaskedSum
/-! # Sharper damping: directions of length at most `s` act as unit directions on a rule that is damped by `s` -/
open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory Complex
namespace AllLive.Proof.Sharp
open MomentMatching MomentMatching.Proof
set_option linter.unusedSectionVars false
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A unit mix of two standard normal variables is standard normal. -/
theorem mix {b t : ℝ} (h : b ^ 2 + t ^ 2 = 1) : (γ1.prod γ1).map (fun q => b * q.1 + t * q.2) = γ1 := by
  have hm : Measurable fun q : ℝ × ℝ => b * q.1 + t * q.2 := by fun_prop
  haveI := (Measure.isProbabilityMeasure_map_iff (μ := γ1.prod γ1) hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun ℓ => ?_)
  rw [charFun_apply_real, charFun_apply_real, integral_map hm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  have e : ∀ q : ℝ × ℝ, exp ((ℓ : ℂ) * ((b * q.1 + t * q.2 : ℝ) : ℂ) * I) =
      exp (((ℓ * b : ℝ) : ℂ) * (q.1 : ℂ) * I) * exp (((ℓ * t : ℝ) : ℂ) * (q.2 : ℂ) * I) := fun q => by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [e]
  rw [integral_prod_mul (f := fun y : ℝ => exp (((ℓ * b : ℝ) : ℂ) * (y : ℂ) * I))
    (g := fun x : ℝ => exp (((ℓ * t : ℝ) : ℂ) * (x : ℂ) * I)), cf1, cf1, cf1, ← Complex.exp_add]
  congr 1
  have hc := congrArg (fun x : ℝ => (x : ℂ)) h
  push_cast at hc ⊢
  linear_combination (-(ℓ : ℂ) ^ 2 / 2) * hc

theorem measurable_Tr (ρ : ℝ) {g : ℝ → ℝ} (hg : Measurable g) : Measurable (Tr ρ g) :=
  (measurable_Sg ρ hg).comp (measurable_const_mul ρ)

/-- Two steps of damping are one step with the product. -/
theorem Tr_Tr {ρ s : ℝ} (hρ : ρ ^ 2 ≤ 1) (hs : s ^ 2 < 1) {g : ℝ → ℝ} (hg : Measurable g) (hb : ExpB g) :
    Tr ρ (Tr s g) = Tr (ρ * s) g := by
  funext x
  have h0 : 0 < 1 - (ρ * s) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg ρ, sq_nonneg s]
  set c := √(1 - (ρ * s) ^ 2) with hc
  have c0 : 0 < c := Real.sqrt_pos.2 h0
  have c2 : c ^ 2 = 1 - (ρ * s) ^ 2 := Real.sq_sqrt h0.le
  have unit : (s * √(1 - ρ ^ 2) / c) ^ 2 + (√(1 - s ^ 2) / c) ^ 2 = 1 := by
    rw [div_pow, div_pow, c2, mul_pow s, Real.sq_sqrt (sub_nonneg.2 hρ), Real.sq_sqrt (sub_nonneg.2 hs.le), ← add_div,
      div_eq_one_iff_eq h0.ne']
    ring
  have hm : Measurable fun q : ℝ × ℝ => s * √(1 - ρ ^ 2) / c * q.1 + √(1 - s ^ 2) / c * q.2 := by fun_prop
  have hf : Measurable fun ξ => g (ρ * s * x + c * ξ) := hg.comp (by fun_prop)
  have hi := integrable_affine hg hb (ρ * s * x) c
  rw [← mix unit, integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable] at hi
  have e : Tr (ρ * s) g x = ∫ ξ, g (ρ * s * x + c * ξ) ∂γ1 := rfl
  have e' := integral_map (μ := γ1.prod γ1) hm.aemeasurable (f := fun ξ => g (ρ * s * x + c * ξ)) hf.aestronglyMeasurable
  rw [mix unit] at e'
  rw [e, e']
  refine Eq.symm ((integral_prod _ hi).trans ?_)
  refine integral_congr_ae (ae_of_all _ fun ξ => integral_congr_ae (ae_of_all _ fun ζ => ?_))
  simp only [Function.comp]
  congr 1; field_simp; ring

theorem Tr_one_add (s : ℝ) {δ : ℝ → ℝ} (hδ : Measurable δ) (hb : ExpB δ) :
    Tr s (fun u => 1 + δ u) = fun u => 1 + Tr s δ u := funext fun x => by
  unfold Tr
  rw [integral_add (integrable_const _) (integrable_affine hδ hb _ _)]; simp
theorem Tr_sub (s : ℝ) {f g : ℝ → ℝ} (hf : Measurable f) (bf : ExpB f) (hg : Measurable g) (bg : ExpB g) :
    Tr s (fun u => f u - g u) = fun u => Tr s f u - Tr s g u := funext fun x => by
  unfold Tr
  exact integral_sub (integrable_affine hf bf _ _) (integrable_affine hg bg _ _)
theorem Tr_mono (s : ℝ) {f g : ℝ → ℝ} (hf : Measurable f) (bf : ExpB f) (hg : Measurable g) (bg : ExpB g)
    (h : ∀ u, f u ≤ g u) (x : ℝ) : Tr s f x ≤ Tr s g x :=
  integral_mono (integrable_affine hf bf _ _) (integrable_affine hg bg _ _) fun _ => h _
theorem expB_const (c : ℝ) : ExpB fun _ => c := ⟨|c|, 0, fun _ => by simp⟩

/-- The scores for the directions `s a` are `s` times those for `a`, plus new noise. -/
theorem scores (a : κ → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1) [Nonempty κ] {s : ℝ} (hs : s ^ 2 ≤ 1) (Y : ι → ℝ) :
    (cpl ι κ).map (fun p => uOf (fun i k => s * a i k) Y p.1 p.2) = ((cpl ι κ).prod (Hermite.γ κ)).map
      fun q i => s * uOf a Y q.1.1 q.1.2 i + √(1 - s ^ 2) * q.2 i := by
  have hsa : ∀ i, ∑ k, (s * a i k) ^ 2 ≤ 1 := fun i => by
    simp only [mul_pow, ← Finset.mul_sum]
    nlinarith [ha i, sq_nonneg s, Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => sq_nonneg (a i k)]
  have hmL : Measurable fun p : (κ → ι → ℝ) × (κ → ℝ) => uOf (fun i k => s * a i k) Y p.1 p.2 :=
    Measurable.of_eval fun i => meas_uOf _ Y i
  have hmR : Measurable fun (q : ((κ → ι → ℝ) × (κ → ℝ)) × (κ → ℝ)) i => s * uOf a Y q.1.1 q.1.2 i + √(1 - s ^ 2) * q.2 i := by
    refine Measurable.of_eval fun i => ?_
    have := meas_uOf a Y i
    fun_prop
  have : IsProbabilityMeasure (cpl ι κ) := by unfold cpl; infer_instance
  have := (Measure.isProbabilityMeasure_map_iff (μ := cpl ι κ) hmL.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := (cpl ι κ).prod (Hermite.γ κ)) hmR.aemeasurable).2 inferInstance
  refine distEqJ _ _ fun ℓ => ?_
  rw [integral_map hmL.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
    integral_map hmR.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)), cfU _ hsa Y ℓ]
  have eR : ∀ q : ((κ → ι → ℝ) × (κ → ℝ)) × (κ → ℝ),
      exp ((∑ j, ℓ j * (s * uOf a Y q.1.1 q.1.2 j + √(1 - s ^ 2) * q.2 j) : ℝ) * I) =
        exp ((∑ j, (s * ℓ j) * uOf a Y q.1.1 q.1.2 j : ℝ) * I) * exp ((∑ j, (√(1 - s ^ 2) * ℓ j) * q.2 j : ℝ) * I) := by
    intro q
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← Finset.sum_add_distrib]
    congr 3
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [eR]
  rw [integral_prod_mul (f := fun q : (κ → ι → ℝ) × (κ → ℝ) => exp ((∑ j, (s * ℓ j) * uOf a Y q.1 q.2 j : ℝ) * I))
    (g := fun z : κ → ℝ => exp ((∑ j, (√(1 - s ^ 2) * ℓ j) * z j : ℝ) * I)), cfU a ha Y, cfG]
  have m : ∑ i, ℓ i * muOf (fun i k => s * a i k) Y i = ∑ i, s * ℓ i * muOf a Y i :=
    Finset.sum_congr rfl fun i _ => by simp only [muOf, mul_assoc, ← Finset.mul_sum]; ring
  have key : qU (fun i k => s * a i k) ℓ = qU a (fun j => s * ℓ j) + ∑ j, (√(1 - s ^ 2) * ℓ j) ^ 2 := by
    have e (k : ι) : ∑ i, ℓ i * (s * a i k) = ∑ i, s * ℓ i * a i k := Finset.sum_congr rfl fun i _ => by ring
    simp only [qU, e, mul_pow, Real.sq_sqrt (sub_nonneg.2 hs), ← Finset.mul_sum]; ring
  rw [m, key, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast; ring

theorem FgR_scaled (a : κ → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1) [Nonempty κ] {s : ℝ} (hs : s ^ 2 ≤ 1)
    {R : ℝ → ℝ} (hR : Measurable R) (hb : ExpB R) :
    FgR (fun i k => s * a i k) (prodR R) = FgR a (prodR (Tr s R)) := by
  funext Y
  obtain ⟨K, k, -, hk, h⟩ := expB_nonneg hb
  have hsa : ∀ i, ∑ k, (s * a i k) ^ 2 ≤ 1 := fun i => by
    simp only [mul_pow, ← Finset.mul_sum]
    nlinarith [ha i, sq_nonneg s, Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => sq_nonneg (a i k)]
  have hmL : Measurable fun p : (κ → ι → ℝ) × (κ → ℝ) => uOf (fun i k => s * a i k) Y p.1 p.2 :=
    Measurable.of_eval fun i => meas_uOf _ Y i
  have hmR : Measurable fun (q : ((κ → ι → ℝ) × (κ → ℝ)) × (κ → ℝ)) i => s * uOf a Y q.1.1 q.1.2 i + √(1 - s ^ 2) * q.2 i := by
    refine Measurable.of_eval fun i => ?_
    have := meas_uOf a Y i
    fun_prop
  have hF : Measurable (prodR (κ := κ) R) := Finset.measurable_prod _ fun i _ => hR.comp (measurable_pi_apply i)
  have : IsProbabilityMeasure (cpl ι κ) := by unfold cpl; infer_instance
  have hi := integrable_prod_uOf _ hsa Y Finset.univ (fun _ => R) K k hk (fun _ => h) fun _ => hR
  have hi' : Integrable (prodR R) ((cpl ι κ).map fun p => uOf (fun i k => s * a i k) Y p.1 p.2) :=
    (integrable_map_measure hF.aestronglyMeasurable hmL.aemeasurable).2 hi
  rw [scores a ha hs Y, integrable_map_measure hF.aestronglyMeasurable hmR.aemeasurable] at hi'
  unfold FgR
  rw [← integral_map hmL.aemeasurable hF.aestronglyMeasurable, scores a ha hs Y,
    integral_map hmR.aemeasurable hF.aestronglyMeasurable]
  refine (integral_prod _ hi').trans (integral_congr_ae (ae_of_all _ fun q => ?_))
  exact integral_fintype_prod_eq_prod (f := fun (i : κ) (ζ : ℝ) => R (s * uOf a Y q.1 q.2 i + √(1 - s ^ 2) * ζ))

/-- The three bounds of the damping step, for directions of squared length at most `γ < 1`. -/
theorem damp (a : κ → ι → ℝ) (δ δp δm : ℝ → ℝ) [Nonempty κ] {γ : ℝ} (γ0 : 0 < γ) (γ1' : γ < 1) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ γ)
    (hδ : Measurable δ) (hp : Measurable δp) (hm : Measurable δm) (bδ : ExpB δ) (bp : ExpB δp) (bm : ExpB δm)
    (hle : ∀ u, δm u ≤ δ u ∧ δ u ≤ δp u) (h1 : ∀ u, -1 ≤ δm u) :
    let hh := Fintype.card κ
    let N := fun r : ℕ => n2 (Tr √(γ * r / hh) δ)
    let d := fun r : ℕ => n2 (Tr √(γ * r / hh) fun u => δp u - δm u)
    let F := FgR a (prodR fun u => 1 + δ u)
    (∫⁻ Y, ENNReal.ofReal ((F Y - 1) ^ 2) ∂Hermite.γ ι) ^ (1 / 2 : ℝ) ≤ ∑ r ∈ Finset.Icc 1 hh, (hh.choose r : ℝ≥0∞) * N r ^ r ∧
      (∫⁻ Y, ENNReal.ofReal ((FgR a (prodR fun u => 1 + δp u) Y - F Y) ^ 2) ∂Hermite.γ ι) ^ (1 / 2 : ℝ) ≤
        ∑ r ∈ Finset.Icc 1 hh, (hh.choose r : ℝ≥0∞) * ((N r + d r) ^ r - N r ^ r) ∧
      (∫⁻ Y, ENNReal.ofReal ((F Y - FgR a (prodR fun u => 1 + δm u) Y) ^ 2) ∂Hermite.γ ι) ^ (1 / 2 : ℝ) ≤
        ∑ r ∈ Finset.Icc 1 hh, (hh.choose r : ℝ≥0∞) * ((N r + d r) ^ r - N r ^ r) := by
  intro hh N d F
  set s := √γ
  have s0 : 0 < s := Real.sqrt_pos.2 γ0
  have s2 : s ^ 2 = γ := Real.sq_sqrt γ0.le
  set a' : κ → ι → ℝ := fun i k => a i k / s
  have ea : a = fun i k => s * a' i k := by funext i k; simp only [a']; field_simp
  have ha' : ∀ i, ∑ k, a' i k ^ 2 ≤ 1 := fun i => by
    simp only [a', div_pow, ← Finset.sum_div, s2]; exact (div_le_one γ0).2 (ha i)
  have e {f : ℝ → ℝ} (hf : Measurable f) (bf : ExpB f) :
      FgR a (prodR fun u => 1 + f u) = FgR a' (prodR fun u => 1 + Tr s f u) := by
    rw [ea, FgR_scaled a' ha' (by linarith) (hf.const_add 1) (expB_add (expB_const 1) bf), Tr_one_add s hf bf]
  have bd : ExpB fun u => δp u - δm u := by simpa [sub_eq_add_neg] using expB_add bp (expB_neg bm)
  have D := dampE_holds ι κ a' (Tr s δ) (Tr s δp) (Tr s δm) inferInstance ha' (measurable_Tr s hδ) (measurable_Tr s hp)
    (measurable_Tr s hm) (Tr_expB s hδ bδ) (Tr_expB s hp bp) (Tr_expB s hm bm)
    (fun u => ⟨Tr_mono s hm bm hδ bδ (fun u => (hle u).1) u, Tr_mono s hδ bδ hp bp (fun u => (hle u).2) u⟩)
    (fun u => by
      have := Tr_mono s measurable_const (expB_const (-1)) hm bm h1 u
      simpa [Tr] using this)
  have hh0 : (0 : ℝ) < hh := by exact_mod_cast Fintype.card_pos
  have t (r : ℕ) (hr : r ∈ Finset.Icc 1 hh) {f : ℝ → ℝ} (hf : Measurable f) (bf : ExpB f) :
      Tr (ρr hh r) (Tr s f) = Tr √(γ * r / hh) f := by
    have hr' : (r : ℝ) / hh ≤ 1 := (div_le_one hh0).2 (by exact_mod_cast (Finset.mem_Icc.1 hr).2)
    rw [Tr_Tr (by rw [ρr, Real.sq_sqrt (by positivity)]; exact hr') (by linarith) hf bf, ρr, ← Real.sqrt_mul (by positivity)]
    congr 2; ring
  simp only [← Tr_sub s hp bp hm bm] at D
  simp only [F, e hδ bδ, e hp bp, e hm bm]
  refine ⟨D.1.trans_eq ?_, D.2.1.trans_eq ?_, D.2.2.trans_eq ?_⟩ <;> refine Finset.sum_congr rfl fun r hr => ?_
  · rw [t r hr hδ bδ]
  · rw [t r hr hδ bδ, t r hr (f := fun u => δp u - δm u) (hp.sub hm) bd]
  · rw [t r hr hδ bδ, t r hr (f := fun u => δp u - δm u) (hp.sub hm) bd]
end AllLive.Proof.Sharp
