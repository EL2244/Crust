import LowerBounds.Squares.Proof.Leak

/-!
# Tools for many attempts

Products of sums of measures, blocks that a function does not read, sums over sets of passes, and two forms of the
bounds on relative entropy that need no subtraction.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace LowerBounds.Squares

open MeasureTheory ProbabilityTheory InformationTheory Classical
open scoped ENNReal NNReal

variable {J n E X : Type*} [Fintype J] [Fintype n] [MeasurableSpace E] [MeasurableSpace X]

lemma sum_pattern {R : Type*} [CommSemiring R] (w : J → Bool → R) :
    ∑ Λ : J → Bool, ∏ j, w j (Λ j) = ∏ j, (w j true + w j false) := by
  have := Finset.prod_univ_sum (fun _ : J => (Finset.univ : Finset Bool)) w
  simp only [Fintype.sum_bool, Fintype.piFinset_univ] at this
  convert this.symm

lemma sum_pattern_at {R : Type*} [CommSemiring R] (w : J → Bool → R) (i : J) (σ : R) :
    ∑ Λ : J → Bool, (∏ j, w j (Λ j)) * (if Λ i then σ else 0) =
      w i true * σ * ∏ j ∈ Finset.univ.erase i, (w j true + w j false) := by
  have h := sum_pattern (fun j t => w j t * if j = i then (if t then σ else 0) else 1)
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true] at h
  rw [h, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · exact Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]

lemma pi_smul' (c : J → ℝ≥0∞) (hc : ∀ j, c j ≠ ∞) (μ : J → Measure E) [∀ j, IsFiniteMeasure (μ j)] :
    Measure.pi (fun j => c j • μ j) = (∏ j, c j) • Measure.pi μ := by
  have : ∀ j, IsFiniteMeasure (c j • μ j) := fun j => Measure.smul_finite _ (hc j)
  refine Measure.pi_eq fun s _ => ?_
  simp [Measure.pi_pi, Finset.prod_mul_distrib]

lemma pi_add_eq_sum (μ : J → Bool → Measure E) [∀ j t, IsFiniteMeasure (μ j t)] :
    Measure.pi (fun j => μ j true + μ j false) = ∑ Λ : J → Bool, Measure.pi fun j => μ j (Λ j) := by
  refine Measure.pi_eq fun s _ => ?_
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.pi_pi, Measure.add_apply]
  exact sum_pattern fun j t => μ j t (s j)

/-- Sets the blocks outside `Λ` to zero. -/
def keep [Zero E] (Λ : J → Bool) (ν : J → E) (j : J) : E := if Λ j then ν j else 0

@[fun_prop] lemma measurable_keep [Zero E] (Λ : J → Bool) : Measurable (keep Λ : (J → E) → J → E) :=
  Measurable.of_eval fun j => by unfold keep; split_ifs <;> fun_prop

lemma pi_map_keep [Zero E] (Λ : J → Bool) (μ : J → Measure E) [∀ j, IsFiniteMeasure (μ j)] :
    (Measure.pi μ).map (keep Λ) = (∏ j, if Λ j then 1 else μ j Set.univ) •
      Measure.pi fun j => if Λ j then μ j else Measure.dirac 0 := by
  have m : ∀ j, Measurable fun x : E => if Λ j then x else 0 := fun j => by split_ifs <;> fun_prop
  have h := Measure.pi_map_pi (μ := μ) (f := fun j x => if Λ j then x else 0) fun j => (m j).aemeasurable
  have : ∀ j, IsFiniteMeasure (if Λ j then μ j else Measure.dirac (0 : E)) := fun j => by split_ifs <;> infer_instance
  rw [← pi_smul' _ (fun j => by split_ifs <;> simp)]
  refine h.trans ?_
  congr 1
  funext j
  split_ifs <;> simp

/-- Blocks that `Φ` does not read contribute their mass. -/
lemma lintegral_pi_keep [Zero E] (Λ : J → Bool) (μ μ' : J → Measure E) [∀ j, IsFiniteMeasure (μ j)]
    [∀ j, IsFiniteMeasure (μ' j)] (h1 : ∀ j, Λ j → μ j = μ' j) (h2 : ∀ j, ¬ Λ j → μ' j Set.univ = 1)
    {Φ : (J → E) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ν, Φ (keep Λ ν) ∂Measure.pi μ =
      (∏ j, if Λ j then 1 else μ j Set.univ) * ∫⁻ ν, Φ (keep Λ ν) ∂Measure.pi μ' := by
  rw [← lintegral_map hΦ (measurable_keep Λ), ← lintegral_map hΦ (measurable_keep Λ), pi_map_keep, pi_map_keep,
    lintegral_smul_measure, lintegral_smul_measure]
  have e1 : (∏ j, if Λ j then 1 else μ' j Set.univ) = 1 :=
    Finset.prod_eq_one fun j _ => by split_ifs with h; exacts [rfl, h2 j h]
  have e2 : (fun j => if Λ j then μ j else Measure.dirac 0) = fun j => if Λ j then μ' j else Measure.dirac 0 := by
    funext j; split_ifs with h; exacts [h1 j h, rfl]
  rw [e1, e2, one_smul, smul_eq_mul]

lemma normal_flat (t : J → n → ℝ≥0) :
    (Measure.pi fun j => normal (t j)).map Function.uncurry = normal (Function.uncurry t) := by
  have := Measure.infinitePi_map_curry_symm (fun j i => gaussianReal 0 (t j i))
  simp only [Measure.infinitePi_eq_pi] at this
  exact this

lemma lintegral_pi_prod (μ : J → Measure E) [∀ j, SigmaFinite (μ j)] {g : J → E → ℝ} (h0 : ∀ j x, 0 ≤ g j x)
    (hi : ∀ j, Integrable (g j) (μ j)) :
    ∫⁻ ν, ENNReal.ofReal (∏ j, g j (ν j)) ∂Measure.pi μ = ENNReal.ofReal (∏ j, ∫ x, g j x ∂μ j) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod_dep hi)
    (ae_of_all _ fun x => Finset.prod_nonneg fun j _ => h0 j _), integral_fintype_prod_eq_prod]

/-- The variational bound for a bounded test function, with no subtraction. -/
lemma test_lintegral (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {L N C : ℝ} (hL : 0 ≤ L)
    (hN : 0 ≤ N) (h : klDiv μ ν ≤ ENNReal.ofReal L) {ψ : X → ℝ} (hψ : Measurable ψ) (lo : ∀ x, -N ≤ ψ x)
    (hi : ∀ x, ψ x ≤ C) :
    ∫⁻ x, ENNReal.ofReal (ψ x + N) ∂μ + 1 ≤ ENNReal.ofReal (L + N) + ∫⁻ x, ENNReal.ofReal (Real.exp (ψ x)) ∂ν := by
  have i1 : Integrable ψ μ := integrable_of_le_of_le hψ.aestronglyMeasurable (ae_of_all _ lo) (ae_of_all _ hi)
    (integrable_const _) (integrable_const _)
  have i2 : Integrable (fun x => Real.exp (ψ x)) ν := integrable_of_le_of_le (by fun_prop)
    (ae_of_all _ fun x => (Real.exp_pos _).le) (ae_of_all _ fun x => Real.exp_le_exp.mpr (hi x))
    (integrable_const 0) (integrable_const _)
  have e2 := ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun x => (Real.exp_pos _).le)
  have p2 : 0 ≤ ∫ x, Real.exp (ψ x) ∂ν := integral_nonneg fun x => (Real.exp_pos _).le
  have i3 : Integrable (fun x => ψ x + N) μ := i1.add (integrable_const _)
  have p3 : ∀ x, 0 ≤ ψ x + N := fun x => by linarith [lo x]
  have key := (test_le_klDiv μ ν hψ i1 p2 e2.ge).trans h
  rw [ENNReal.ofReal_le_ofReal_iff hL, probReal_univ] at key
  rw [← e2, ← ofReal_integral_eq_lintegral_ofReal i3 (ae_of_all _ p3), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (integral_nonneg p3) zero_le_one, ← ENNReal.ofReal_add (by linarith) p2,
    integral_add i1 (integrable_const _)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The same from a bound on the chances of all events. -/
lemma event_lintegral (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {C ι ε N T : ℝ} (hC : 0 ≤ C)
    (hι : 0 < ι) (hι1 : ι ≤ 1) (hε : 0 ≤ ε) (hN : 0 ≤ N) (hT : 0 ≤ T)
    (h : ∀ E, MeasurableSet E → μ.real E ≤ C * ν.real E ^ ι + ε) {ψ : X → ℝ} (hψ : Measurable ψ) (hi : ∀ x, ψ x ≤ T) :
    ∫⁻ x, ENNReal.ofReal (ψ x + N) ∂μ ≤
      ENNReal.ofReal (C * (1 - ι) / ι + ε * T + N) + ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (Real.exp (ψ x)) ∂ν := by
  have i2 : Integrable (fun x => Real.exp (ψ x)) ν := integrable_of_le_of_le (by fun_prop)
    (ae_of_all _ fun x => (Real.exp_pos _).le) (ae_of_all _ fun x => Real.exp_le_exp.mpr (hi x))
    (integrable_const 0) (integrable_const _)
  rw [← ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun x => (Real.exp_pos _).le)]
  set Z := ∫ x, Real.exp (ψ x) ∂ν with hZ
  have Z0 : 0 ≤ Z := integral_nonneg fun x => (Real.exp_pos _).le
  have A0 : 0 ≤ C * (1 - ι + ι * Z) := mul_nonneg hC (add_nonneg (by linarith) (by positivity))
  have step : ∀ t ∈ Set.Ioi (0 : ℝ), μ {x | t < max (ψ x) 0} ≤
      ENNReal.ofReal (C * (1 - ι + ι * Z) * Real.exp (-ι * t)) + (Set.Iio T).indicator (fun _ => ENNReal.ofReal ε) t := by
    intro t ht
    have e : {x | t < max (ψ x) 0} = {x | t < ψ x} := by ext x; simp [not_lt.mpr (le_of_lt (Set.mem_Ioi.mp ht))]
    rw [e]
    by_cases htT : t < T
    swap
    · have : {x | t < ψ x} = ∅ := Set.eq_empty_of_forall_notMem fun x hx => htT (lt_of_lt_of_le hx (hi x))
      simp [this]
    have m : MeasurableSet {x | t < ψ x} := measurableSet_lt measurable_const hψ
    have mk : ν.real {x | t < ψ x} ≤ Real.exp (-t) * Z := by
      have := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => (Real.exp_pos (ψ x)).le) i2 (Real.exp t)
      have sub : ν.real {x | t < ψ x} ≤ ν.real {x | Real.exp t ≤ Real.exp (ψ x)} :=
        measureReal_mono fun x hx => Real.exp_le_exp.mpr (le_of_lt hx)
      rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos t)]
      nlinarith [Real.exp_pos t]
    have b1 : ν.real {x | t < ψ x} ^ ι ≤ (1 - ι + ι * Z) * Real.exp (-ι * t) := by
      refine (Real.rpow_le_rpow measureReal_nonneg mk hι.le).trans ?_
      have := rpow_one_add_le_one_add_mul_self (s := Z - 1) (by linarith) hι.le hι1
      rw [add_sub_cancel] at this
      rw [Real.mul_rpow (Real.exp_pos _).le Z0, ← Real.exp_mul, mul_comm, show -t * ι = -ι * t by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    rw [Set.indicator_of_mem (show t ∈ Set.Iio T from htT), ← ENNReal.ofReal_add (by positivity) hε,
      ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal ((h _ m).trans (by nlinarith [mul_le_mul_of_nonneg_left b1 hC]))
  have main : ∫⁻ x, ENNReal.ofReal (max (ψ x) 0) ∂μ ≤ ENNReal.ofReal (C * (1 - ι + ι * Z) / ι) + ENNReal.ofReal (ε * T) := by
    rw [lintegral_eq_lintegral_meas_lt (f := fun x => max (ψ x) 0) μ (ae_of_all _ fun x => le_max_right _ _) (by fun_prop)]
    refine (setLIntegral_mono' measurableSet_Ioi step).trans ?_
    rw [lintegral_add_left (by fun_prop)]
    refine add_le_add (le_of_eq ?_) (le_of_eq ?_)
    · rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hι) 0).const_mul _)
        (ae_of_all _ fun t => by positivity), integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hι)]
      congr 1
      simp only [mul_zero, Real.exp_zero]
      field_simp
    · rw [lintegral_indicator measurableSet_Iio, setLIntegral_const, Measure.restrict_apply measurableSet_Iio,
        Set.Iio_inter_Ioi, Real.volume_Ioo, sub_zero, ENNReal.ofReal_mul hε]
  calc _ ≤ ∫⁻ x, ENNReal.ofReal (max (ψ x) 0) + ENNReal.ofReal N ∂μ := lintegral_mono fun x =>
        (ENNReal.ofReal_le_ofReal (add_le_add (le_max_left _ _) le_rfl)).trans ENNReal.ofReal_add_le
    _ ≤ ENNReal.ofReal (C * (1 - ι + ι * Z) / ι) + ENNReal.ofReal (ε * T) + ENNReal.ofReal N := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
        gcongr
    _ = _ := by
        have h1 : 0 ≤ C * (1 - ι) / ι := div_nonneg (mul_nonneg hC (by linarith)) hι.le
        rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) hN, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        field_simp
        ring

/-- An upper bound on relative entropy from a bound on the logarithm of the ratio of densities. -/
lemma klDiv_le_of_log_le (ρ : Measure X) {f g N χ : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hN : Measurable N) (hχ : Measurable χ) (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ x, 0 ≤ g x) (N0 : ∀ x, 0 ≤ N x)
    (χ0 : ∀ x, 0 ≤ χ x) (fg : ∀ x, g x = 0 → f x = 0) (hle : ∀ x, Real.log (f x / g x) + N x ≤ χ x)
    [IsFiniteMeasure (ρ.withDensity fun x => ENNReal.ofReal (f x))]
    (mass : (ρ.withDensity fun x => ENNReal.ofReal (g x)) Set.univ =
      (ρ.withDensity fun x => ENNReal.ofReal (f x)) Set.univ) :
    klDiv (ρ.withDensity fun x => ENNReal.ofReal (f x)) (ρ.withDensity fun x => ENNReal.ofReal (g x)) +
        ∫⁻ x, ENNReal.ofReal (N x) ∂(ρ.withDensity fun x => ENNReal.ofReal (f x)) ≤
      ∫⁻ x, ENNReal.ofReal (χ x) ∂(ρ.withDensity fun x => ENNReal.ofReal (f x)) := by
  set ν := ρ.withDensity fun x => ENNReal.ofReal (g x) with hν
  have fin : IsFiniteMeasure ν := ⟨mass ▸ measure_lt_top _ _⟩
  have rm : Measurable fun x => ENNReal.ofReal (f x / g x) := by fun_prop
  have e : (ρ.withDensity fun x => ENNReal.ofReal (f x)) = ν.withDensity fun x => ENNReal.ofReal (f x / g x) := by
    rw [hν, ← withDensity_mul _ (by fun_prop) rm]
    congr 1
    funext x
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (g0 x)]
    by_cases h : g x = 0
    · simp [h, fg x h]
    · rw [mul_div_cancel₀ _ h]
  rw [e] at mass ⊢
  have fin2 : IsFiniteMeasure (ν.withDensity fun x => ENNReal.ofReal (f x / g x)) := e ▸ inferInstance
  rw [withDensity_apply (fun x => ENNReal.ofReal (f x / g x)) MeasurableSet.univ, Measure.restrict_univ] at mass
  rw [klDiv_withDensity_self _ rm, lintegral_withDensity_eq_lintegral_mul _ rm (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ rm (by fun_prop),
    ← ENNReal.add_le_add_iff_right (measure_ne_top ν Set.univ)]
  conv_lhs => rw [mass]
  rw [← lintegral_add_left (by fun_prop), ← lintegral_add_left (by fun_prop), ← lintegral_one,
    ← lintegral_add_left (by fun_prop)]
  refine lintegral_mono fun x => ?_
  have r0 : 0 ≤ f x / g x := div_nonneg (f0 x) (g0 x)
  have k0 := klFun_nonneg r0
  simp only [Pi.mul_apply, ENNReal.toReal_ofReal r0]
  rw [← ENNReal.ofReal_mul r0, ← ENNReal.ofReal_mul r0, ← ENNReal.ofReal_add k0 (mul_nonneg r0 (N0 x)),
    ← ENNReal.ofReal_add (add_nonneg k0 (mul_nonneg r0 (N0 x))) r0, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (mul_nonneg r0 (χ0 x)) zero_le_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [klFun_apply]
  nlinarith [mul_le_mul_of_nonneg_left (hle x) r0]

end LowerBounds.Squares

end
