import LowerBounds.Squares.Main

/-!
# The leak: instances that meet the hypotheses, and a control

An engine with one opened square for each coordinate meets the hypotheses of the bound for one pass, and leaks. The
zero nonce, which breaks the condition on the mean square alone, leaks less than the bound. A constant nonce meets the
hypotheses of the bound for many attempts with a finite loss, and the bound is not empty there.
-/

noncomputable section

namespace LowerBounds.Squares.Witness

open MeasureTheory ProbabilityTheory InformationTheory MvPolynomial LowerBounds.Squares
open scoped ENNReal NNReal

/-- The squares of `K` cells modulo 3, all shown as 1. -/
def ones (K : ℕ) : List (Shown (ZMod 3) (Fin K)) := (List.finRange K).map fun a => ⟨X a ^ 2, 1⟩

lemma solves_ones {K : ℕ} {F : Type*} [Field F] [Algebra (ZMod 3) F] (x : Fin K → F) :
    Solves (ones K) x ↔ ∀ i, x i = 1 ∨ x i = -1 := by
  simp only [Solves, ones, List.mem_map, List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
    map_pow, aeval_X, map_one]
  exact forall_congr' fun i => by rw [sq]; exact mul_self_eq_one_iff

/-- One hidden sign for each coordinate. -/
def signEngine (K : ℕ) : Engine (ZMod 3) (Fin K) (Fin K → Bool) Unit K K where
  cells r i := if r i then 1 else -1
  shown _ := ()
  list _ := ones K
  roots _ := Finset.univ
  poly _ i := X i
  lift _ p i := if p i = 1 then 1 else -1
  solves r := (solves_ones _).mpr fun i => by split_ifs <;> simp
  few _ := by simp
  triangular _ := by
    unfold ones
    induction List.finRange K with
    | nil => exact Triangular.nil
    | cons a l ih => exact Triangular.square a 1 ih (by simp)
  squares _ a _ := ⟨1, by simp [ones]⟩
  pinned _ := by
    refine (Set.Finite.pi' fun _ : Fin K => Set.toFinite ({1, -1} : Set (AlgebraicClosure (ZMod 3)))).subset ?_
    rintro _ ⟨x, hx, rfl⟩ i
    simpa [nonceAt] using (solves_ones x).mp hx i

/-- With one sign for each of 2,816 coordinates and the ratio 160, every simulator of a pass loses something. -/
theorem signEngine_leaks (P : Measure (Fin 2816 → Bool)) [IsProbabilityMeasure P] (e : ℝ≥0) (he : 0 < e)
    (Ω : Measure (Unit × (Fin 2816 → ℝ))) [IsProbabilityMeasure Ω] :
    0 < klDiv (passDist P (signEngine 2816).shown (signEngine 2816).nonce (fun _ => 1) (fun _ => 1 / 160)
      (fun _ => e * 1)) ((normal fun _ => e * 1).prod Ω) := by
  have sq1 : ∀ r i, (signEngine 2816).nonce r i ^ 2 = 1 := fun r i => by
    simp only [Engine.nonce, signEngine]; split_ifs <;> norm_num
  refine lt_of_lt_of_le ?_ (squares (ZMod 3) _ _ _ 2816 2816 (signEngine 2816) P 1 160 e one_pos (by norm_num) he
    (by simp [sq1]) Ω)
  have he' : (0 : ℝ) < e := he
  have := Real.log_lt_log (by norm_num : (0 : ℝ) < 2 ^ 2) (by norm_num : (2 : ℝ) ^ 2 < 161)
  rw [Real.log_pow] at this
  rw [ENNReal.ofReal_pos]
  refine mul_pos (by positivity) ?_
  norm_num at this ⊢
  linarith

lemma klDiv_normalAt {n : Type*} [Fintype n] (m : n → ℝ) {β T : n → ℝ≥0} (hβ : ∀ i, 0 < β i) (hT : ∀ i, 0 < T i) :
    klDiv (normalAt m β) (normal T) = ENNReal.ofReal (∫ x, ellN m β T x ∂normalAt m β) := by
  have e := normalAt_eq_withDensity m hβ hT
  have ac : normalAt m β ≪ normal T := e ▸ withDensity_absolutelyContinuous _ _
  have l : llr (normalAt m β) (normal T) =ᵐ[normalAt m β] ellN m β T := by
    refine ac.ae_le ?_
    have := Measure.rnDeriv_withDensity (normal T) (f := fun x => ENNReal.ofReal (Real.exp (ellN m β T x))) (by fun_prop)
    rw [← e] at this
    filter_upwards [this] with x hx
    rw [llr, hx, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  rw [klDiv_of_ac_of_integrable ac ((integrable_ellN _ _ _ _ _).congr l.symm), integral_congr_ae l]
  simp

/-- **Control.** The zero nonce takes one value, and breaks the condition on the mean square alone. With nonce variance
1, ratio 1/10 and `h = 1`, a simulator stays under the bound. -/
theorem control_mean_square :
    FewNonces (fun _ : Unit => ()) (fun _ => (0 : Fin 1 → ℝ)) 1 ∧
    ∃ Ω : Measure (Unit × (Fin 1 → ℝ)), IsProbabilityMeasure Ω ∧
      klDiv (passDist (Measure.dirac ()) (fun _ : Unit => ()) (fun _ => (0 : Fin 1 → ℝ)) (fun _ => 1) (fun _ => 10)
        (fun _ => 1 / 11)) ((normal fun _ => 1 / 11).prod Ω) <
      ENNReal.ofReal (1 / (1 + 1) * (1 / 2 * Real.log (1 + 1 / 10) - Real.log 1)) := by
  refine ⟨fun v => by simp, ?_⟩
  have pc : IsProbabilityMeasure (Measure.count : Measure Unit) := ⟨by simp⟩
  set c : Fin 1 → ℝ≥0 := fun _ => 11 with hc
  refine ⟨Measure.count.prod (noise c 1), inferInstance, ?_⟩
  have ha : ∀ _ : Fin 1, (0 : ℝ≥0) < 1 := fun _ => one_pos
  have hb : ∀ _ : Fin 1, (0 : ℝ≥0) < 10 := fun _ => by norm_num
  have hab : ∀ i : Fin 1, (1 : ℝ≥0) + 10 = c i := fun _ => by norm_num [hc]
  have hs : ∀ i : Fin 1, (1 / 11 : ℝ≥0) = 1 * 1 ^ 2 / c i := fun _ => by norm_num [hc]
  obtain ⟨Z, Z0, pp, e1, mass⟩ := pass_as_piece (Measure.dirac ()) (fun _ : Unit => ()) (fun _ => (0 : Fin 1 → ℝ))
    ha hb hab hs
  have e2 := prior_reorder ha (fun _ => by norm_num [hc]) hs ((Measure.count : Measure Unit).prod (noise c 1))
  set inv : (Unit × (Fin 1 → ℝ)) × (Fin 1 → ℝ) → (Fin 1 → ℝ) × Unit × (Fin 1 → ℝ) :=
    fun q => (fun i => -(1 / 11) * q.2 i, q.1) with hinv
  have im : Measurable inv := by simp only [hinv]; fun_prop
  have rm : Measurable (reorder (fun _ => 1) c : (Fin 1 → ℝ) × Unit × (Fin 1 → ℝ) → _) := by unfold reorder; fun_prop
  have li : inv ∘ reorder (fun _ => 1) c = id := by
    funext q
    refine Prod.ext (funext fun i => ?_) rfl
    simp only [hinv, Function.comp_apply, reorder, back, hc, id]
    push_cast; ring
  have back' : ∀ μ : Measure ((Fin 1 → ℝ) × Unit × (Fin 1 → ℝ)), (μ.map (reorder (fun _ => 1) c)).map inv = μ :=
    fun μ => by rw [Measure.map_map im rm, li, Measure.map_id]
  set W : Unit → ℝ := fun r => (Measure.dirac ()).real {r} / Z with hW
  have W0 : ∀ r, 0 ≤ W r := fun r => div_nonneg measureReal_nonneg Z0.le
  have dm := measurable_dens W (fun _ : Unit => ()) (fun _ => (0 : Fin 1 → ℝ)) (fun _ _ => 10) c
  have e3 := sumDist_dens (a := fun _ _ => 1) (h := 1) (fun _ : Unit => ()) (fun _ => (0 : Fin 1 → ℝ)) (fun _ => hb)
    (fun _ => hab) W0
  simp only [Finset.univ_unique, Finset.sum_singleton] at e3 mass
  erw [mass, ENNReal.ofReal_one, one_smul] at e3
  have p1 : IsProbabilityMeasure _ := e1 ▸ (Measure.isProbabilityMeasure_map_iff rm.aemeasurable).2 inferInstance
  have step : klDiv (pieceDist (noise c) Measure.count (dens W (fun _ : Unit => ()) (fun _ => (0 : Fin 1 → ℝ))
      (fun _ _ => 10) c) 1 1 0) ((Measure.count.prod (noise c 1)).prod (noise c 1)) =
      klDiv (sumDist (noise c) Measure.count (dens W (fun _ : Unit => ()) (fun _ => (0 : Fin 1 → ℝ))
        (fun _ _ => 10) c) (1 + 1) 0) (Measure.count.prod (noise c (1 + 1))) := by
    have f1 : IsFiniteMeasure ((((Measure.count : Measure Unit).prod (noise c 1)).prod (noise c 1)).withDensity
      (smooth (noise c) (dens W (fun _ : Unit => ()) (fun _ => (0 : Fin 1 → ℝ)) (fun _ _ => 10) c) 0 ∘ absorb)) :=
      inferInstanceAs (IsFiniteMeasure (pieceDist _ _ _ _ _ _))
    have e5 : (1 : Unit × (Fin 1 → ℝ) → ℝ≥0∞) ∘ absorb = 1 := rfl
    have f2 : IsFiniteMeasure ((((Measure.count : Measure Unit).prod (noise c 1)).prod (noise c 1)).withDensity
      ((1 : Unit × (Fin 1 → ℝ) → ℝ≥0∞) ∘ absorb)) := by rw [e5, withDensity_one]; infer_instance
    have := klDiv_withDensity_comp (((Measure.count : Measure Unit).prod (noise c 1)).prod (noise c 1))
      measurable_absorb (measurable_smooth (N := noise c) dm 0) measurable_one
    rwa [e5, withDensity_one, withDensity_one, map_absorb _ (noise_add c)] at this
  have e6 : (Measure.count : Measure Unit).prod (noise c (1 + 1)) = (noise c (1 + 1)).map (Prod.mk ()) := by
    rw [← Measure.dirac_prod]
    congr 1
    exact Measure.ext_of_lintegral _ fun f _ => by rw [lintegral_count, tsum_fintype, lintegral_dirac]; simp
  rw [← back' (passDist _ _ _ _ _ _), ← back' (Measure.prod _ _)]
  refine (klDiv_map_le _ _ im).trans_lt ?_
  rw [e1, e2, step, e3, e6]
  refine (klDiv_map_le _ _ measurable_prodMk_left).trans_lt ?_
  rw [noise, klDiv_normalAt _ (beta_pos (fun _ => hb) (fun _ => hab) _) fun _ => by norm_num [hc],
    integral_ellN_centre (fun _ => hb) (fun _ => hab)]
  have l1 := Real.le_log_one_add_of_nonneg (x := 1 / 10) (by norm_num)
  have l2 : Real.log (12 / 10) ≤ 0.19 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.quadratic_le_exp_of_nonneg (x := 0.19) (by norm_num)
    linarith
  rw [ENNReal.ofReal_lt_ofReal_iff (by rw [Real.log_one]; linarith)]
  simp only [score, hc, Finset.univ_unique, Finset.sum_singleton, Real.log_one]
  norm_num at l1 l2 ⊢
  linarith

lemma klDiv_le_log {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {k : ℝ} (hk : 0 ≤ k) (h : μ ≤ ENNReal.ofReal (Real.exp k) • ν) : klDiv μ ν ≤ ENNReal.ofReal k := by
  have ac : μ ≪ ν := (Measure.absolutelyContinuous_of_le h).trans Measure.smul_absolutelyContinuous
  have r1 : μ.rnDeriv ν ≤ᵐ[ν] fun _ => ENNReal.ofReal (Real.exp k) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _) fun s hs _ => ?_
    rw [Measure.setLIntegral_rnDeriv ac, setLIntegral_const]
    simpa using h s
  have e : μ = ν.withDensity fun x => ENNReal.ofReal (min (μ.rnDeriv ν x).toReal (Real.exp k)) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ ν ac]
    refine withDensity_congr_ae ?_
    filter_upwards [r1] with x hx
    rw [min_eq_left (ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hx),
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx)]
  have p0 : ∀ x, 0 ≤ min (μ.rnDeriv ν x).toReal (Real.exp k) := fun x => le_min ENNReal.toReal_nonneg (Real.exp_pos _).le
  have fin : IsFiniteMeasure (ν.withDensity fun x => ENNReal.ofReal (min (μ.rnDeriv ν x).toReal (Real.exp k))) :=
    e ▸ inferInstance
  have := klDiv_le_of_log_le ν (f := fun x => min (μ.rnDeriv ν x).toReal (Real.exp k)) (g := fun _ => 1)
    (N := fun _ => 0) (χ := fun _ => k) (by fun_prop) measurable_const measurable_const measurable_const p0
    (fun _ => zero_le_one) (fun _ => le_rfl) (fun _ => hk) (by simp) (fun x => by
      rw [div_one, add_zero]
      rcases (p0 x).eq_or_lt with h0 | h0
      · rw [← h0, Real.log_zero]; exact hk
      · exact (Real.log_le_iff_le_exp h0).mpr (min_le_right _ _)) (by rw [← e]; simp)
  rw [← e] at this
  simpa using this

/-- A constant nonce in one coordinate, one attempt, ratio 3: the hypotheses for many attempts hold with a loss of 5
nats, and the bound asks for a loss above zero. -/
theorem constant_meets :
    (∀ ν : Fin 1 → ℝ, relSq (fun _ => 1) ν ≤ 1 ^ 2 → 1 / 2 * Real.exp (logRatio (fun _ => 1) (fun _ => 1) ν) ≤ 1) ∧
    (∃ Ω : Measure (Unit × (Fin 1 → Bool × (Fin 1 → ℝ))), IsProbabilityMeasure Ω ∧
      ∀ ν : Fin 1 → Fin 1 → ℝ, (∀ j, relSq (fun _ => 1) (ν j) ≤ 1 ^ 2) →
        klDiv (viewDist (Measure.dirac ()) (fun _ : Unit => ()) (fun _ _ _ => 1) (fun _ => 1) (fun _ => 1 / 3) (1 / 2) ν)
          Ω ≤ ENNReal.ofReal 5) ∧
    tail 1 (1 / 100) 1 1 ≤ 1 ∧
    slack 1 1 (tail 1 (1 / 100) 1 1) (1 / 100) (1 + 1 / 3) 1 1 (1 / 2 * Real.log (1 + 1 / 100 * 3)) <
      owed 1 1 1 (tail 1 (1 / 100) 1 1) (1 / 100) (1 / 2) (1 / 2 * Real.log (1 + 3)) := by
  have l2 := Real.log_two_lt_d9
  have l2' := Real.log_two_gt_d9
  have test : ∀ ν : Fin 1 → ℝ, 1 / 2 * Real.exp (logRatio (fun _ => 1) (fun _ => 1) ν) ≤ 1 := fun ν => by
    have h1 := logRatio_le (a := fun _ : Fin 1 => 1) (fun _ => one_pos) (fun _ => 1) ν
    have h2 : Real.exp (logRatio (fun _ => 1) (fun _ => 1) ν) ≤ Real.exp (Real.log 2) :=
      Real.exp_le_exp.mpr (h1.trans (by simp; linarith))
    rw [Real.exp_log two_pos] at h2
    linarith
  have t0 : 0 ≤ tail 1 (1 / 100) 1 1 := (Real.exp_pos _).le
  have t1 : tail 1 (1 / 100) 1 1 ≤ 1 / 2 ^ 24 := by
    have e2 : tail 1 (1 / 100) 1 1 ≤ Real.exp (-(24 : ℕ)) := Real.exp_le_exp.mpr (by push_cast; norm_num; linarith)
    refine e2.trans ?_
    rw [Real.exp_neg, ← Real.exp_one_pow, one_div]
    gcongr
    linarith [Real.add_one_le_exp 1]
  refine ⟨fun ν _ => test ν, ?_, t1.trans (by norm_num), ?_⟩
  · set R : Measure (Bool × (Fin 1 → ℝ)) := outcome (fun _ => 1) (1 / 2) 0 with hR
    have prob : ∀ (b : Fin 1 → ℝ≥0) (q : ℝ) m, 0 ≤ q → q ≤ 1 → IsProbabilityMeasure (outcome b q m) := fun b q m h0 h1 =>
      ⟨by
        simp only [outcome, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
          Measure.map_apply (by fun_prop : Measurable fun ζ : Fin 1 → ℝ => (true, m + ζ)) MeasurableSet.univ,
          Set.preimage_univ]
        rw [← ENNReal.ofReal_add h0 (by linarith)]; simp⟩
    have pR : IsProbabilityMeasure R := prob _ _ _ (by norm_num) (by norm_num)
    set u := (MeasurableEquiv.funUnique (Fin 1) (Bool × (Fin 1 → ℝ))).symm with hu
    have one : ∀ (μ : Measure (Bool × (Fin 1 → ℝ))) [IsProbabilityMeasure μ], (Measure.pi fun _ : Fin 1 => μ) = μ.map u :=
      fun μ _ => ((measurePreserving_funUnique μ (Fin 1)).symm _).map_eq.symm
    have p2 : IsProbabilityMeasure (R.map u) := (Measure.isProbabilityMeasure_map_iff u.measurable.aemeasurable).2 inferInstance
    refine ⟨(R.map u).map (Prod.mk ()), (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance, fun ν hν => ?_⟩
    set q := 1 / 2 * Real.exp (logRatio (fun _ => 1) (fun _ => 1) (ν 0)) with hq
    have q0 : 0 ≤ q := by positivity
    have pA := prob (fun _ => 1 / 3) q ((fun _ => 1) + ν 0) q0 (test _)
    have e : (fun j => attempt (fun _ => 1) (fun _ => 1 / 3) (1 / 2) (fun _ => 1) (ν j)) =
        fun _ => outcome (fun _ => 1 / 3) q ((fun _ => 1) + ν 0) := by
      funext j; rw [Subsingleton.elim j 0]; rfl
    have p3 : IsProbabilityMeasure ((outcome (fun _ : Fin 1 => 1 / 3) q ((fun _ => 1) + ν 0)).map u) :=
      (Measure.isProbabilityMeasure_map_iff u.measurable.aemeasurable).2 inferInstance
    rw [viewDist, Measure.dirac_bind Measurable.of_discrete, e, one]
    refine (klDiv_map_le _ _ (by fun_prop)).trans ((klDiv_map_le _ _ u.measurable).trans
      (klDiv_le_log _ _ (by norm_num) ?_))
    have e5 : (2 : ℝ) * Real.exp 4 ≤ Real.exp 5 := by
      rw [show (5 : ℝ) = 1 + 4 by norm_num, Real.exp_add]
      gcongr; linarith [Real.add_one_le_exp 1]
    have e6 : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
    have dom : normalAt ((fun _ : Fin 1 => (1 : ℝ)) + ν 0) (fun _ => 1 / 3) ≤
        ENNReal.ofReal (Real.exp 4) • normal fun _ => 1 := by
      rw [normalAt_eq_withDensity (T := fun _ => 1) _ (fun _ => by norm_num) fun _ => one_pos, ← withDensity_const]
      refine withDensity_mono (ae_of_all _ fun z => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      have h1 := hν 0
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      simp only [relSq, ellN, ell, Finset.univ_unique, Finset.sum_singleton, Pi.add_apply] at h1 ⊢
      norm_num at h1 ⊢
      rw [abs_le] at h1
      nlinarith [sq_nonneg (2 * z 0 - 3 * (1 + ν 0 0))]
    have m1 : (normal fun _ : Fin 1 => 1 / 3).map (fun ζ => (true, (fun _ => (1 : ℝ)) + ν 0 + ζ)) =
        (normalAt ((fun _ => 1) + ν 0) fun _ => 1 / 3).map (Prod.mk true) := by
      rw [← normal_map_add, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    have m2 := Measure.map_mono dom (by fun_prop : Measurable (Prod.mk true : (Fin 1 → ℝ) → Bool × (Fin 1 → ℝ)))
    rw [hR, outcome, outcome, m1, smul_add, smul_smul, smul_smul, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp only [zero_add]
    rw [Measure.map_smul _ measurable_prodMk_left.aemeasurable] at m2
    refine add_le_add (fun s => ?_) fun s => ?_
    · have := m2 s
      simp only [Measure.smul_apply, smul_eq_mul] at this ⊢
      refine (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (test _))).trans (this.trans ?_)
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _
    · simp only [Measure.smul_apply, smul_eq_mul]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _
  · have a1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / 100 * 3 by norm_num)
    have a2 : 0 ≤ Real.log (1 + 1 / 100 * 3) := Real.log_nonneg (by norm_num)
    have a3 : Real.log (1 + 3) = 2 * Real.log 2 := by
      rw [show (1 + 3 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have a4 := Real.add_one_le_exp (-((1 : ℕ) : ℝ) * (1 / 100) ^ 2 / 2)
    simp only [slack, owed, a3, Nat.cast_one, Real.log_one, pow_one, mul_zero, sub_zero, one_mul] at a4 ⊢
    generalize tail 1 (1 / 100) 1 1 = τ at *
    generalize Real.exp _ = E at *
    generalize Real.log (1 + 1 / 100 * 3) = l at *
    have b1 : 0.99 * 0.99 ≤ (1 - τ) * E := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    have b2 : (1 + τ) * ((1 + 1 / 3) * 1 ^ 2 / (2 * (1 / 100)) + 1 / 2 * l + 1 + 2 * (1 / 100) * 1 ^ 2 + 1 / 2 * l) ≤
        2 * 70 := mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left b2 t0]

end LowerBounds.Squares.Witness

end
