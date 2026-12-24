import LowerBounds.Reject.Talk.Calls.Witness.Grouped
/-! # The protocol of grouped calls passes as its test does, and has the same error -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory ProbabilityTheory Real Function Finset Common
open LowerBounds.Reject.Gauss (Vec State hell honest)
open scoped ENNReal

variable {T R n m : ℕ} {D : Type} [MeasurableSpace D] [Countable D] [MeasurableSingletonClass D]
  {M : Gauss.Model T R n D} {grp : Fin m → Finset (Fin T)} {keep : Fin m → D → (Fin T → State R n) → ℝ}

theorem lintegral_data (p : PMF D) (f : D → ℝ≥0∞) : ∫⁻ d, f d ∂p.toMeasure = mean p f := by
  rw [lintegral_countable', mean]
  exact tsum_congr fun d => by rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton d), mul_comm]

omit [MeasurableSpace D] [Countable D] [MeasurableSingletonClass D] in
theorem Factors.testOk (hF : Factors M grp keep) : M.TestOk := fun d => by
  rw [show M.acc d = fun x => ∏ a, keep a d x from funext (hF.2 d)]
  exact ⟨Finset.measurable_prod _ fun a _ => (hF.1 a d).1, fun x =>
    ⟨prod_nonneg fun a _ => ((hF.1 a d).2.1 x).1, prod_le_one₀ (fun a _ => ((hF.1 a d).2.1 x).1) fun a _ =>
      ((hF.1 a d).2.1 x).2⟩⟩

theorem prob_unit : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := ⟨by simp⟩

theorem measurable_fill (S : Finset (Fin T)) : Measurable (fill (R := R) (n := n) S) :=
  Measurable.of_eval fun i => by
    unfold fill
    split_ifs with h
    exacts [(measurable_pi_apply _).fst, measurable_const]

theorem grouped_ok (hF : Factors M grp keep) : (grouped M grp keep).Ok := by
  refine ⟨⟨PMF.toMeasure.isProbabilityMeasure _, fun _ => Measure.dirac.isProbabilityMeasure,
    fun _ _ _ => measurable_of_countable _⟩, fun _ => prob_unit, fun _ _ => (Set.to_countable _).measurableSet,
    fun _ _ => (Set.to_countable _).measurableSet, fun _ _ b => MeasurableSet.const (true = b), fun a S l b => ?_⟩
  have h : Measurable fun p : D × (S → Hold R n Unit) × ℝ => keep a p.1 (fill S p.2.1) :=
    measurable_from_prod_countable_right fun d => (hF.1 a d).1.comp ((measurable_fill S).comp measurable_fst)
  have h1 := measurableSet_lt measurable_snd.snd h
  cases b
  · convert h1.compl using 1
    ext p; simp [grouped]
  · convert h1 using 1
    ext p; simp [grouped]

omit [Countable D] [MeasurableSingletonClass D] in
theorem tapes_good (hF : Factors M grp keep) (d : D) (x : Fin T → State R n) :
    (grouped M grp keep).tapes {γ | ∀ a, γ a < keep a d x} = ENNReal.ofReal (M.acc d x) := by
  have := prob_unit
  have e : {γ : Fin m → ℝ | ∀ a, γ a < keep a d x} = Set.pi (univ : Finset (Fin m)) fun a => Set.Iio (keep a d x) := by
    ext γ; simp
  rw [e, hF.2, ENNReal.ofReal_prod_of_nonneg fun a _ => ((hF.1 a d).2.1 x).1]
  refine (Measure.infinitePi_pi (fun _ : Fin m => volume.restrict (Set.Ico (0 : ℝ) 1))
    fun _ _ => measurableSet_Iio).trans (prod_congr rfl fun a _ => ?_)
  rw [Measure.restrict_apply measurableSet_Iio, Set.inter_comm, Set.Ico_inter_Iio, min_eq_right ((hF.1 a d).2.1 x).2,
    Real.volume_Ico, sub_zero]

omit [Countable D] [MeasurableSingletonClass D] in
theorem states_preserving : MeasurePreserving (fun (x : Fin T → Hold R n Unit) i => (x i).1)
    (grouped M grp keep).play (Measure.pi M.stateDist) :=
  measurePreserving_pi (fun i => (M.stateDist i).prod (Measure.dirac ())) M.stateDist fun _ => measurePreserving_fst

theorem grouped_pass (hF : Factors M grp keep) : (grouped M grp keep).pass = M.passHonest := by
  have hs : Measurable fun (x : Fin T → Hold R n Unit) i => (x i).1 :=
    (states_preserving (M := M) (grp := grp) (keep := keep)).measurable
  have := prob_unit
  have : IsProbabilityMeasure (grouped M grp keep).tapes := by
    change IsProbabilityMeasure (Measure.infinitePi fun _ : Fin m => volume.restrict (Set.Ico (0 : ℝ) 1))
    infer_instance
  refine (lintegral_data M.data _).trans (congrArg (mean M.data) (funext fun d => ?_))
  have e : {p : (Fin T → Hold R n Unit) × (Fin m → ℝ) | ∃ l k, (grouped M grp keep).Passes d p.1 p.2 l k} =
      {p | ∀ a, p.2 a < keep a d fun i => (p.1 i).1} := by
    ext p; simp [grouped_passes hF]
  have hm : MeasurableSet {p : (Fin T → Hold R n Unit) × (Fin m → ℝ) | ∀ a, p.2 a < keep a d fun i => (p.1 i).1} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun a => measurableSet_lt ((measurable_pi_apply a).comp measurable_snd)
      ((hF.1 a d).1.comp (hs.comp measurable_fst))
  rw [e, Measure.prod_apply hm, Gauss.Model.playDist_honest,
    ← states_preserving.lintegral_comp (hF.testOk d).1.ennreal_ofReal]
  exact lintegral_congr fun x => tapes_good hF d fun i => (x i).1

omit [Countable D] [MeasurableSingletonClass D] in
theorem grouped_chance (hF : Factors M grp keep) (j : Fin T) (d : D) (x : Fin T → Hold R n Unit) (v : Log T Bool)
    (k : Fin 1) (s : State R n) : (grouped M grp keep).chance j d x v k s =
      if v = yes T m then ENNReal.ofReal (M.acc d (update (fun i => (x i).1) j s)) else 0 := by
  have := prob_unit
  have : IsProbabilityMeasure (grouped M grp keep).tapes := by
    change IsProbabilityMeasure (Measure.infinitePi fun _ : Fin m => volume.restrict (Set.Ico (0 : ℝ) 1))
    infer_instance
  have hu : ∀ ω : Unit, (fun i => (update x j (s, ω) i).1) = update (fun i => (x i).1) j s := fun ω => by
    funext i
    by_cases h : i = j
    · subst h; simp
    · simp [update_of_ne h]
  unfold Calls.chance
  split_ifs with h
  · have e : {p : Unit × (Fin m → ℝ) | ∃ l, (grouped M grp keep).Passes d (update x j (s, p.1)) p.2 l k ∧
        see {j}ᶜ l = v} = Set.univ ×ˢ {γ | ∀ a, γ a < keep a d (update (fun i => (x i).1) j s)} := by
      ext p; simp [grouped_passes hF, hu, h, see_yes]
    rw [e, Measure.prod_prod, tapes_good hF]
    simp [grouped]
  · have e : {p : Unit × (Fin m → ℝ) | ∃ l, (grouped M grp keep).Passes d (update x j (s, p.1)) p.2 l k ∧
        see {j}ᶜ l = v} = ∅ := by
      ext p; simp [grouped_passes hF, see_yes, Ne.symm h]
    rw [e, measure_empty]

theorem grouped_keyFree (hF : Factors M grp keep) {ε : ℝ} (hk : M.KeyFreeChecked ε) : (grouped M grp keep).KeyFree ε := by
  intro j
  obtain ⟨G, hG, he⟩ := hk j
  have hp := states_preserving (M := M) (grp := grp) (keep := keep)
  refine ⟨fun v _ p => if v = yes T m then G p.1 (fun i => (p.2.1 i).1, p.2.2) else 0, fun v _ => ?_, ?_⟩
  · refine Measurable.ite (MeasurableSet.const _) (measurable_from_prod_countable_right fun d => ?_) measurable_const
    exact (hG d).comp ((hp.measurable.comp measurable_fst).prodMk measurable_snd)
  rw [grouped_pass hF]
  refine le_trans (le_of_eq ?_) he
  refine (lintegral_data M.data _).trans (congrArg (mean M.data) (funext fun d => ?_))
  have hE := Gauss.Model.measurable_error (M := M) j d hF.testOk (hG d)
  have h1 : Measurable fun p : (Fin T → State R n) × Vec R n =>
      ∫⁻ z, ENNReal.ofReal (hell (M.passDensity j d p.1 p.2 z) (G d (p.1, z))) := hE.lintegral_prod_right'
  have h2 : Measurable fun x : Fin T → State R n =>
      ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hell (M.passDensity j d x u z) (G d (x, z))) ∂volume ∂M.keyDist j :=
    h1.lintegral_prod_right'
  rw [Gauss.Model.playDist_honest, ← hp.lintegral_comp h2]
  refine lintegral_congr fun x => lintegral_congr fun u => ?_
  rw [tsum_eq_single (yes T m) fun v hv => by simp [Setting.density, grouped_chance hF, hv, hell]]
  simp only [Fin.sum_univ_one, if_true, Setting.density, grouped_chance hF]
  refine lintegral_congr fun z => ?_
  rw [ENNReal.toReal_ofReal ((hF.testOk d).2 _).1]
  rfl

end LowerBounds.Reject.Talk
