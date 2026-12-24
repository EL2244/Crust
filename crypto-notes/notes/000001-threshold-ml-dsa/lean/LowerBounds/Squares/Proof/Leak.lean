import LowerBounds.Squares.Proof.Decoder

/-!
# Proof of the leak of one pass

Completing the square turns the tilt by `exp θ` into a shift of the density of nonce plus noise. The core inequality
then applies, and the tilt favours long nonces, so the mean square on a pass is at least the mean square before.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace LowerBounds.Squares

open MeasureTheory ProbabilityTheory InformationTheory Classical
open scoped ENNReal NNReal

variable {n Run A : Type*} [Fintype n] [Fintype Run]

/-- The shift, rescaled and negated. -/
def back (a c : n → ℝ≥0) (v : n → ℝ) (i : n) : ℝ := -(c i / a i) * v i

@[fun_prop] lemma measurable_back (a c : n → ℝ≥0) : Measurable (back a c) := by unfold back; fun_prop
@[fun_prop] lemma measurable_logRatio (a : n → ℝ≥0) (x : n → ℝ) : Measurable (logRatio a x) := by
  unfold logRatio; fun_prop

lemma logRatio_add_ell {a b c x v z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : c = a + b) :
    -((2 * x * v + v ^ 2) / (2 * a)) + ell (x + v) b c z = ell x b c (z + -(c / a) * v) := by
  simp only [ell]
  generalize Real.log (c / b) = l
  subst hc
  field_simp
  ring

/-- A tilt is a shift. -/
lemma tilt_is_shift {a b c : n → ℝ≥0} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, a i + b i = c i)
    (x v : n → ℝ) {φ : (n → ℝ) → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (logRatio a x v)) * φ (x + v + g) ∂normal b =
      ∫⁻ z, ENNReal.ofReal (Real.exp (ellN x b c (z + back a c v))) * φ z ∂normal c := by
  have hc0 : ∀ i, 0 < c i := fun i => hc i ▸ add_pos (ha i) (hb i)
  rw [lintegral_const_mul _ (by fun_prop), ← lintegral_map (g := (x + v + ·)) hφ (by fun_prop), normal_map_add,
    normalAt_eq_withDensity _ hb hc0, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hφ,
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun z => ?_
  rw [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3
  simp only [logRatio, ellN, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => logRatio_add_ell (ha i) (hb i) (by exact_mod_cast (hc i).symm)

lemma normal_map_back {a c s : n → ℝ≥0} {h : ℝ≥0} (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i)
    (hs : ∀ i, s i = h * a i ^ 2 / c i) : (normal s).map (back a c) = noise c h := by
  refine normal_map_mul (fun i => -(c i / a i)) _ _ fun i => ?_
  have h1 : (0 : ℝ) < a i := ha i
  have h2 : (0 : ℝ) < c i := hc i
  rw [hs i]; push_cast; field_simp

lemma noise_one (c : n → ℝ≥0) : noise c 1 = normal c := by simp [noise]

lemma logRatio_le {a : n → ℝ≥0} (ha : ∀ i, 0 < a i) (x v : n → ℝ) : logRatio a x v ≤ ∑ i, x i ^ 2 / (2 * a i) := by
  rw [logRatio, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : (0 : ℝ) < a i := ha i
  rw [← neg_div]
  gcongr
  nlinarith [sq_nonneg (x i + v i)]

/-- The tilt favours long nonces, so the mean score on a pass is at least the capacity. -/
lemma gain_score (a b : A → n → ℝ≥0) (c : n → ℝ≥0) (h : ℝ≥0) (s : A) (hb : ∀ i, 0 < b s i)
    (hc : ∀ i, a s i + b s i = c i) (p : Run → ℝ) (hp : ∀ r, 0 ≤ p r) (hp1 : ∑ r, p r = 1) (y : Run → n → ℝ)
    (hm : ∑ i, (a s i : ℝ) / (c i + h * a s i) ≤ ∑ r, p r * ∑ i, y r i ^ 2 / (c i + h * a s i)) :
    (∑ r, p r * Real.exp (gain a c h s (y r))) * ∑ i, Real.log (c i / b s i) / 2 ≤
      ∑ r, p r * Real.exp (gain a c h s (y r)) * score a b c h s (y r) := by
  have h1 : ∀ i, (0 : ℝ) < b s i := hb
  have h3 : ∀ i, (0 : ℝ) ≤ a s i := fun i => (a s i).2
  have h4 : (0 : ℝ) ≤ h := h.2
  have h5 : ∀ i, (c i : ℝ) = a s i + b s i := fun i => by exact_mod_cast (hc i).symm
  have h2 : ∀ i, (0 : ℝ) < c i := fun i => by rw [h5]; linarith [h1 i, h3 i]
  have h6 : ∀ i, (0 : ℝ) < c i + h * a s i := fun i => by have := h2 i; have := h3 i; positivity
  set U : Run → ℝ := fun r => ∑ i, y r i ^ 2 / (c i + h * a s i) with hU
  set m : ℝ := ∑ r, p r * U r with hm'
  set k : ℝ := ∑ i, Real.log ((c i + h * a s i) / c i) / 2 with hk
  have eg : ∀ r, gain a c h s (y r) = h / 2 * U r - k := fun r => by
    simp only [gain, hU, hk, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by have := h6 i; field_simp
  have es : ∀ r, ∑ i, Real.log (c i / b s i) / 2 + (U r - m) / 2 ≤ score a b c h s (y r) := fun r => by
    have : ∑ i, Real.log (c i / b s i) / 2 + (U r - ∑ i, (a s i : ℝ) / (c i + h * a s i)) / 2 ≤
        score a b c h s (y r) := by
      simp only [score, hU, ← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have g1 := Real.one_sub_inv_le_log_of_pos (div_pos (h6 i) (h2 i))
      rw [inv_div, Real.log_div (h6 i).ne' (h2 i).ne'] at g1
      rw [Real.log_div (h2 i).ne' (h1 i).ne', Real.log_div (h6 i).ne' (h1 i).ne']
      have g2 : y r i ^ 2 / (c i + h * a s i) / 2 ≤ (1 + h) * c i * y r i ^ 2 / (2 * (c i + h * a s i) ^ 2) := by
        rw [div_div, div_le_div_iff₀ (by have := h6 i; positivity) (by have := h6 i; positivity)]
        have : (c i : ℝ) + h * a s i ≤ (1 + h) * c i := by nlinarith [h5 i, h1 i, mul_nonneg h4 (h1 i).le]
        nlinarith [mul_nonneg (sq_nonneg (y r i)) (h6 i).le, mul_le_mul_of_nonneg_left this
          (mul_nonneg (sq_nonneg (y r i)) (h6 i).le)]
      have g3 : (c i : ℝ) / (c i + h * a s i) = a s i / (c i + h * a s i) + 2 * (b s i / (2 * (c i + h * a s i))) := by
        have := h6 i
        field_simp
        exact h5 i
      linarith
    linarith
  have cheb : 0 ≤ ∑ r, p r * Real.exp (gain a c h s (y r)) * (U r - m) := by
    have z : ∑ r, p r * Real.exp (h / 2 * m - k) * (U r - m) = 0 := by
      simp only [mul_right_comm (p _) (Real.exp _), ← Finset.sum_mul, mul_sub (p _), Finset.sum_sub_distrib, hp1]
      simp [hm']
    rw [← z]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [eg, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hp r)
    rcases le_total m (U r) with g | g
    · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (by linarith)
    · exact mul_le_mul_of_nonpos_right (Real.exp_le_exp.mpr (by nlinarith)) (by linarith)
  calc _ ≤ ∑ r, p r * Real.exp (gain a c h s (y r)) * (∑ i, Real.log (c i / b s i) / 2 + (U r - m) / 2) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← mul_div_assoc, ← Finset.sum_div]
        linarith
    _ ≤ _ := Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left (es r) (mul_nonneg (hp r) (Real.exp_pos _).le)

variable [Fintype A] [MeasurableSpace A] [DiscreteMeasurableSpace A] [MeasurableSpace Run] [DiscreteMeasurableSpace Run]

lemma card_le_of_fewNonces {X : Type*} [DecidableEq X] {shown : Run → A} {x : Run → X} {M : ℕ} (hM : FewNonces shown x M) (s : A) :
    ((Finset.univ.filter fun r => shown r = s).image x).card ≤ M := by
  have := hM s
  rwa [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_filter_univ]

/-- Puts the rescaled shift last. -/
def reorder (a c : n → ℝ≥0) (q : (n → ℝ) × A × (n → ℝ)) : (A × (n → ℝ)) × (n → ℝ) := (q.2, back a c q.1)

/-- A pass is the last piece of a mixture. -/
lemma pass_as_piece (P : Measure Run) [IsProbabilityMeasure P] (shown : Run → A) (x : Run → n → ℝ) {a b c s : n → ℝ≥0}
    {h : ℝ≥0} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, a i + b i = c i)
    (hs : ∀ i, s i = h * a i ^ 2 / c i) :
    ∃ Z : ℝ, 0 < Z ∧ IsProbabilityMeasure (passDist P shown x a b s) ∧ (passDist P shown x a b s).map (reorder a c) =
      pieceDist (noise c) Measure.count (dens (fun r => P.real {r} / Z) shown x (fun _ => b) c) 1 h 0 ∧
      ∑ r, P.real {r} / Z * Real.exp (gain (fun _ : A => a) c h (shown r) (x r)) = 1 := by
  have hc0 : ∀ i, 0 < c i := fun i => hc i ▸ add_pos (ha i) (hb i)
  set B := P.prod ((normal s).prod (normal b)) with hB
  set θ : Run × (n → ℝ) × (n → ℝ) → ℝ := fun q => logRatio a (x q.1) q.2.1 with hθ
  have θm : Measurable θ := measurable_from_prod_countable_right fun r => by simp only [hθ]; fun_prop
  have θi : Integrable (fun q => Real.exp (θ q)) B := by
    refine (integrable_const (∑ r, Real.exp (∑ i, x r i ^ 2 / (2 * a i)))).mono' (by fun_prop) (ae_of_all _ fun q => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (Real.exp_le_exp.mpr (logRatio_le ha _ _)).trans (Finset.single_le_sum
      (f := fun r => Real.exp (∑ i, x r i ^ 2 / (2 * a i))) (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ _))
  have prob : IsProbabilityMeasure (B.tilted θ) := isProbabilityMeasure_tilted θi
  set Z := ∫ q, Real.exp (θ q) ∂B with hZ
  have Z0 : 0 < Z := integral_exp_pos θi
  set W : Run → ℝ := fun r => P.real {r} / Z with hW
  have W0 : ∀ r, 0 ≤ W r := fun r => div_nonneg measureReal_nonneg Z0.le
  set Ψ : (n → ℝ) × A × (n → ℝ) → (A × (n → ℝ)) × (n → ℝ) := fun q => (q.2, back a c q.1) with hΨ
  have Ψm : Measurable Ψ := by simp only [hΨ]; fun_prop
  have vm : Measurable fun q : Run × (n → ℝ) × (n → ℝ) => (q.2.1, shown q.1, x q.1 + q.2.1 + q.2.2) :=
    measurable_from_prod_countable_right fun r => by fun_prop
  have hback := normal_map_back ha hc0 hs
  have e1 : (passDist P shown x a b s).map Ψ =
      pieceDist (noise c) Measure.count (dens W shown x (fun _ => b) c) 1 h 0 := by
    refine Measure.ext_of_lintegral _ fun φ hφ => ?_
    have dm := measurable_dens W shown x (fun _ => b) c
    have m0 : Measurable fun q : Run × (n → ℝ) × (n → ℝ) => φ (Ψ (q.2.1, shown q.1, x q.1 + q.2.1 + q.2.2)) :=
      hφ.comp (Ψm.comp vm)
    have m1 : Measurable fun q : Run × (n → ℝ) × (n → ℝ) =>
        ENNReal.ofReal (Real.exp (θ q) / Z) * φ (Ψ (q.2.1, shown q.1, x q.1 + q.2.1 + q.2.2)) := by fun_prop
    have m2 : Measurable fun q : (A × (n → ℝ)) × (n → ℝ) => dens W shown x (fun _ => b) c (absorb q) * φ q :=
      (dm.comp measurable_absorb).mul hφ
    rw [lintegral_map hφ Ψm, passDist, lintegral_map (f := fun q => φ (Ψ q)) (hφ.comp Ψm) vm, lintegral_tilted, pieceDist, smooth_dens_zero,
      lintegral_withDensity_eq_lintegral_mul _ (dm.comp measurable_absorb) hφ]
    change ∫⁻ q, ENNReal.ofReal (Real.exp (θ q) / Z) * φ (Ψ (q.2.1, shown q.1, x q.1 + q.2.1 + q.2.2)) ∂B =
      ∫⁻ q, dens W shown x (fun _ => b) c (absorb q) * φ q ∂_
    rw [hB, lintegral_prod _ m1.aemeasurable, lintegral_fintype, lintegral_prod_symm _ m2.aemeasurable, ← hback,
      lintegral_map m2.lintegral_prod_left' (by fun_prop), noise_one]
    have e2 : ∀ v, ∫⁻ p, dens W shown x (fun _ => b) c (absorb (p, back a c v)) * φ (p, back a c v)
        ∂(Measure.count : Measure A).prod (normal c) = ∑ r, ∫⁻ z,
          ENNReal.ofReal (W r * Real.exp (ellN (x r) b c (z + back a c v))) * φ ((shown r, z), back a c v) ∂normal c :=
      fun v => lintegral_mix (normal c) shown
        (g := fun r z => ENNReal.ofReal (W r * Real.exp (ellN (x r) b c (z + back a c v)))) (fun r => by fun_prop)
        (φ := fun p => φ (p, back a c v)) (by fun_prop)
    simp_rw [e2]
    rw [lintegral_finsetSum _ fun r _ => Measurable.lintegral_prod_right' (f := fun q : (n → ℝ) × (n → ℝ) =>
      ENNReal.ofReal (W r * Real.exp (ellN (x r) b c (q.2 + back a c q.1))) * φ ((shown r, q.2), back a c q.1))
      (by fun_prop)]
    refine Finset.sum_congr rfl fun r _ => ?_
    have m3 : Measurable fun y : (n → ℝ) × (n → ℝ) =>
        ENNReal.ofReal (Real.exp (θ (r, y)) / Z) * φ (Ψ (y.1, shown r, x r + y.1 + y.2)) :=
      m1.comp (measurable_prodMk_left (x := r))
    rw [lintegral_prod _ m3.aemeasurable, ← lintegral_mul_const _ m3.lintegral_prod_right']
    refine lintegral_congr fun v => ?_
    have e3 := tilt_is_shift ha hb hc (x r) v (φ := fun z => φ ((shown r, z), back a c v)) (by fun_prop)
    simp_rw [ENNReal.ofReal_mul (W0 r), mul_assoc]
    rw [lintegral_const_mul _ (by fun_prop), ← e3, ← lintegral_const_mul _ (by fun_prop),
      ← lintegral_mul_const _ (by fun_prop)]
    refine lintegral_congr fun g => ?_
    simp only [hΨ, hθ, hW]
    rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul measureReal_nonneg,
      ofReal_measureReal]
    ring
  have pp : IsProbabilityMeasure (passDist P shown x a b s) := (Measure.isProbabilityMeasure_map_iff vm.aemeasurable).2 inferInstance
  have hb' : ∀ (_ : A) i, 0 < b i := fun _ => hb
  have hc' : ∀ (_ : A) i, a i + b i = c i := fun _ => hc
  have mass : ∑ r, W r * Real.exp (gain (fun _ : A => a) c h (shown r) (x r)) = 1 := by
    have t1 := congrArg (fun μ : Measure _ => μ Set.univ)
      (map_pieceDist Measure.count (noise_add c) (measurable_dens W shown x (fun _ => b) c) 1 h 0)
    have pp' : IsProbabilityMeasure ((passDist P shown x a b s).map Ψ) := (Measure.isProbabilityMeasure_map_iff Ψm.aemeasurable).2 inferInstance
    simp only [← e1, Measure.map_apply measurable_absorb MeasurableSet.univ, Set.preimage_univ, measure_univ,
      sumDist_dens (a := fun _ => a) shown x hb' hc' W0, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      smul_eq_mul, Measure.map_apply measurable_prodMk_left MeasurableSet.univ, mul_one] at t1
    rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => mul_nonneg (W0 r) (Real.exp_pos _).le, eq_comm,
      ENNReal.ofReal_eq_one] at t1
    exact t1
  exact ⟨Z, Z0, pp, e1, mass⟩

lemma prior_reorder {a c s : n → ℝ≥0} {h : ℝ≥0} (ha : ∀ i, 0 < a i) (hc0 : ∀ i, 0 < c i)
    (hs : ∀ i, s i = h * a i ^ 2 / c i) (Ω : Measure (A × (n → ℝ))) [IsFiniteMeasure Ω] :
    ((normal s).prod Ω).map (reorder a c) = Ω.prod (noise c h) := by
  have : (reorder a c : (n → ℝ) × A × (n → ℝ) → _) = Prod.map id (back a c) ∘ Prod.swap := by funext q; rfl
  rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), Measure.prod_swap,
    ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id, normal_map_back ha hc0 hs]

theorem leak (P : Measure Run) [IsProbabilityMeasure P] (shown : Run → A) (x : Run → n → ℝ) {a b c s : n → ℝ≥0}
    {h : ℝ≥0} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, a i + b i = c i) (hh : 0 < h)
    (hs : ∀ i, s i = h * a i ^ 2 / c i) {M : ℕ} (hM : FewNonces shown x M)
    (hm : ∑ i, (a i : ℝ) / (c i + h * a i) ≤ ∑ r, P.real {r} * ∑ i, x r i ^ 2 / (c i + h * a i))
    (Ω : Measure (A × (n → ℝ))) [IsProbabilityMeasure Ω] :
    ENNReal.ofReal (h / (1 + h) * (∑ i, Real.log (c i / b i) / 2 - Real.log M)) ≤
      klDiv (passDist P shown x a b s) ((normal s).prod Ω) := by
  have hc0 : ∀ i, 0 < c i := fun i => hc i ▸ add_pos (ha i) (hb i)
  obtain ⟨Z, Z0, pp, e1, mass⟩ := pass_as_piece P shown x ha hb hc hs
  set W : Run → ℝ := fun r => P.real {r} / Z with hW
  have W0 : ∀ r, 0 ≤ W r := fun r => div_nonneg measureReal_nonneg Z0.le
  have e4 := prior_reorder ha hc0 hs Ω
  have Ψm : Measurable (reorder a c : (n → ℝ) × A × (n → ℝ) → _) := by unfold reorder; fun_prop
  have hb' : ∀ (_ : A) i, 0 < b i := fun _ => hb
  have hc' : ∀ (_ : A) i, a i + b i = c i := fun _ => hc
  change ∑ r, W r * _ = 1 at mass
  refine le_trans ?_ (klDiv_map_le _ _ Ψm)
  rw [e1, e4]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (core (a := fun _ => a) shown x hb' hc' W0 (card_le_of_fewNonces hM) hh Ω)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have gs := gain_score (fun _ : Unit => a) (fun _ => b) c h () hb hc (fun r => P.real {r})
    (fun r => measureReal_nonneg) (by simp) x hm
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mass, one_mul]
  have gs' := div_le_div_of_nonneg_right gs Z0.le
  rw [mul_div_right_comm, Finset.sum_div, Finset.sum_div] at gs'
  have e5 : ∀ r (u : ℝ), P.real {r} * u / Z = W r * u := fun r u => by simp only [hW]; ring
  simp only [mul_assoc, e5] at gs'
  simp only [← mul_assoc] at gs'
  change (∑ r, W r * Real.exp (gain (fun _ : A => a) c h (shown r) (x r))) * _ ≤
    ∑ r, W r * Real.exp (gain (fun _ : A => a) c h (shown r) (x r)) *
      score (fun _ : A => a) (fun _ => b) c h (shown r) (x r) at gs'
  rw [mass, one_mul] at gs'
  linarith

theorem leakWidths_holds : LeakWidthsClaim := by
  intro Run View _ _ _ _ _ _ K M P _ shown x a b h ha hb hh hM hm Ω _
  have := leak P shown x (c := fun i => a i + b i) (s := fun i => h * a i ^ 2 / (a i + b i)) ha hb (fun _ => rfl) hh
    (fun _ => rfl) hM ?_ Ω
  · refine le_trans (le_of_eq ?_) this
    have e1 : ∀ i, ((a i + b i : ℝ≥0) : ℝ) / b i = 1 + a i / b i := fun i => by
      have : (0 : ℝ) < b i := hb i
      push_cast; field_simp; ring
    simp only [e1]
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    have := hm i
    rw [integral_fintype (Integrable.of_finite)] at this
    simp only [← mul_div_assoc, ← Finset.sum_div]
    gcongr
    exact this

theorem leak_holds : LeakClaim := by
  intro Run View _ _ _ _ _ _ K M P _ shown x a Γ e ha hΓ he hM hm Ω _
  have ha' : (0 : ℝ) < a := ha
  have hΓ' : (0 : ℝ) < Γ := hΓ
  have := leak P shown x (a := fun _ => a) (b := fun _ => a / Γ) (c := fun _ => a + a / Γ) (s := fun _ => e * a)
    (h := e * (1 + 1 / Γ)) (fun _ => ha) (fun _ => div_pos ha hΓ) (fun _ => rfl) (by positivity)
    (fun _ => by field_simp) hM ?_ Ω
  · refine le_trans (le_of_eq ?_) this
    have e1 : ((a + a / Γ : ℝ≥0) : ℝ) / ((a / Γ : ℝ≥0) : ℝ) = 1 + Γ := by push_cast; field_simp; ring
    simp only [e1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    push_cast
    ring
  · rw [integral_fintype (Integrable.of_finite)] at hm
    simp only [← Finset.sum_div, ← mul_div_assoc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    gcongr
    exact hm

end LowerBounds.Squares

end
