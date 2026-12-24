import LowerBounds.Reject.Talk.Calls.Held.Statement
import LowerBounds.Reject.Talk.Calls.Witness.Basic
/-! # How far the bounds reach

Groups of parties whose calls hold the only terms act as one signer each. So dense graphs pass often: once in 20
attempts for five triples and a pair, and at least four times in five for one call among all 17
parties. The model has no verifier. Each sum has one term that is not zero, and no call reads what its parties hold. -/
noncomputable section
namespace LowerBounds.Reject.Talk.Held
open MeasureTheory ProbabilityTheory Real Function Finset Common
open LowerBounds.Reject.Gauss (Vec State hell honest)
open scoped ENNReal

variable {T R n m : ℕ} {D : Type} [MeasurableSpace D]

/-- Each call holds the only term of its group and cuts on it. The parties hold none. -/
def boxed (M : Gauss.Model m R n D) (grp : Fin m → Finset (Fin T)) (keep : Fin m → D → State R n → ℝ) :
    Held T R n 1 D Unit Bool (Fin m) ℝ where
  data := M.data.toMeasure
  chal d _ := M.chal d
  width := M.width
  share _ _ := 0
  spread _ _ := 0
  coins _ := Measure.dirac ()
  tape a := (M.stateDist a).prod (volume.restrict (Set.Ico 0 1))
  next _ l := if h : l.length < m ∧ l = yes T l.length then some (.out ⟨_, h.1⟩ (grp ⟨_, h.1⟩) none) else none
  send _ _ _ _ := true
  answer a _ d _ _ γ := decide (γ.2 < keep a d γ.1)
  verdict _ l := if l = yes T m then some 0 else none
  callShare := M.share
  callSpread := M.spread
  parties := grp

/-- The same test seen at fixed terms, as a model with no state. -/
def aux (T : ℕ) (M : Gauss.Model m R n D) (k : Fin m → ℝ) : Gauss.Model T R n D :=
  { data := M.data, chal := M.chal, width := M.width, share := fun _ _ => 0, spread := fun _ _ => 0, acc := fun _ _ => ∏ a, k a }

variable {M : Gauss.Model m R n D} {grp : Fin m → Finset (Fin T)} {keep : Fin m → D → State R n → ℝ}

theorem boxed_run (d : D) (x : Fin T → Hold R n Unit) (γ : Fin m → State R n × ℝ) (t : ℕ) :
    (boxed M grp keep).run d x γ t =
      (grouped (aux T M fun a => keep a d (γ a).1) grp fun a _ _ => keep a d (γ a).1).run d x (fun a => (γ a).2) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Calls.run, Calls.run, ih]; rfl

/-- The test of `M` is the product of the chances `keep`. -/
def Loc (M : Gauss.Model m R n D) (keep : Fin m → D → State R n → ℝ) : Prop :=
  (∀ a d, Measurable (keep a d) ∧ ∀ s, 0 ≤ keep a d s ∧ keep a d s ≤ 1) ∧ ∀ d x, M.acc d x = ∏ a, keep a d (x a)

theorem boxed_passes (hL : Loc M keep) {d : D} {x : Fin T → Hold R n Unit} {γ : Fin m → State R n × ℝ} {l : Log T Bool}
    {k : Fin 1} : (boxed M grp keep).Passes d x γ l k ↔ l = yes T m ∧ ∀ a, (γ a).2 < keep a d (γ a).1 := by
  have hF : Factors (aux T M fun a => keep a d (γ a).1) grp fun a _ _ => keep a d (γ a).1 :=
    ⟨fun a _ => ⟨measurable_const, fun _ => (hL.1 a d).2 _, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩
  refine Iff.trans ?_ (grouped_passes (x := x) (γ := fun a => (γ a).2) (d := d) (k := k) hF)
  unfold Calls.Passes
  simp only [boxed_run]
  rfl

theorem unif_lt {r : ℝ} (h : r ≤ 1) : (volume.restrict (Set.Ico (0 : ℝ) 1)) (Set.Iio r) = ENNReal.ofReal r := by
  rw [Measure.restrict_apply measurableSet_Iio, Set.inter_comm, Set.Ico_inter_Iio, min_eq_right h, Real.volume_Ico, sub_zero]

theorem boxed_tapes (hL : Loc M keep) (d : D) (y : Fin m → State R n) :
    (boxed M grp keep).tapes {γ | ∀ a, (γ a).2 < keep a d (y a)} = ENNReal.ofReal (M.acc d y) := by
  have := prob_unit
  have e : {γ : Fin m → State R n × ℝ | ∀ a, (γ a).2 < keep a d (y a)} =
      Set.pi (univ : Finset (Fin m)) fun a => Set.univ ×ˢ Set.Iio (keep a d (y a)) := by
    ext γ; simp
  rw [e, hL.2, ENNReal.ofReal_prod_of_nonneg fun a _ => ((hL.1 a d).2 _).1]
  refine (Measure.infinitePi_pi (fun a : Fin m => (M.stateDist a).prod (volume.restrict (Set.Ico (0 : ℝ) 1)))
    fun _ _ => MeasurableSet.univ.prod measurableSet_Iio).trans (prod_congr rfl fun a _ => ?_)
  rw [Measure.prod_prod, measure_univ, one_mul, unif_lt ((hL.1 a d).2 _).2]

theorem boxed_reach {g : Fin T → Fin m} (hg : ∀ j a, j ∈ grp a ↔ a = g j) (j : Fin T) :
    (boxed M grp keep).reach j = {none, some (g j)} := by
  ext e; cases e <;> simp [Held.reach, boxed, hg]

theorem boxed_share {g : Fin T → Fin m} (hg : ∀ j a, j ∈ grp a ↔ a = g j) (j : Fin T) :
    (boxed M grp keep).sums.share j = M.share (g j) := by
  funext r
  change (∑ e ∈ (boxed M grp keep).reach j, e.elim ((boxed M grp keep).share j) (boxed M grp keep).callShare r : ℝ) = _
  rw [boxed_reach hg, sum_pair (by simp)]; simp [boxed]

theorem boxed_spread {g : Fin T → Fin m} (hg : ∀ j a, j ∈ grp a ↔ a = g j) (hs : ∀ a r, 0 < M.spread a r) (j : Fin T) :
    (boxed M grp keep).sums.spread j = M.spread (g j) := by
  funext r
  change √(∑ e ∈ (boxed M grp keep).reach j, _) = _
  rw [boxed_reach hg, sum_pair (by simp)]; simp [boxed, Held.keyVar, sqrt_sq (hs _ r).le]

theorem boxed_fit {g : Fin T → Fin m} (hg : ∀ j a, j ∈ grp a ↔ a = g j) (hs : ∀ a r, 0 < M.spread a r) (hp : M.PiecesOk)
    (j : Fin T) (s : State R n) (f : Option (Fin m) → State R n) (hf : f none = 0) :
    (boxed M grp keep).fit j s f (some (g j)) = s := by
  have h1 : ∀ r, M.spread (g j) r ≠ 0 := fun r => (hs _ r).ne'
  have h2 : ∀ r, M.share (g j) r ≠ 0 := fun r => (hp.2.1 _ r).ne'
  have h3 : ∀ r, M.width r ≠ 0 := fun r => (hp.1 r).ne'
  unfold Held.fit
  rw [if_pos (by simp [boxed, hg]), boxed_reach hg]
  ext rk <;> simp [boxed, Held.keyVar, Held.pieceVar, hf, h1, h2, h3]

theorem boxed_fresh (j : Fin T) : ∀ᵐ f ∂(boxed M grp keep).fresh j, f none = 0 := by
  have h0 : ∀ᵐ u ∂(Measure.pi fun _ : Fin R × Fin n => gaussianReal 0 (0 : ℝ).toNNReal), u = 0 := by
    refine Measure.ae_eq_pi (f := fun _ a => a) (f' := fun _ _ => 0) fun i => ?_
    simp [Filter.EventuallyEq]
  have h1 : ∀ᵐ s ∂(Held.gaussState (n := n) ((boxed M grp keep).keyVar j none) ((boxed M grp keep).pieceVar j none)), s = 0 := by
    have e : Held.gaussState (n := n) ((boxed M grp keep).keyVar j none) ((boxed M grp keep).pieceVar j none) =
        (Measure.pi fun _ : Fin R × Fin n => gaussianReal 0 (0 : ℝ).toNNReal).prod
          (Measure.pi fun _ : Fin R × Fin n => gaussianReal 0 (0 : ℝ).toNNReal) := by
      simp [Held.gaussState, Held.keyVar, Held.pieceVar, boxed]
    rw [e]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h0, Measure.quasiMeasurePreserving_snd.ae h0] with s a b
    exact Prod.ext a b
  have : ∀ e, IsProbabilityMeasure (Held.gaussState (n := n) ((boxed M grp keep).keyVar j e) ((boxed M grp keep).pieceVar j e)) :=
    fun e => by unfold Held.gaussState; infer_instance
  exact (measurePreserving_eval (fun e => Held.gaussState (n := n) ((boxed M grp keep).keyVar j e) ((boxed M grp keep).pieceVar j e)) none).quasiMeasurePreserving.ae h1

variable [Countable D] [MeasurableSingletonClass D]

omit [MeasurableSpace D] [Countable D] [MeasurableSingletonClass D] in
theorem Loc.testOk (hL : Loc M keep) : M.TestOk := fun d => by
  rw [show M.acc d = fun x => ∏ a, keep a d (x a) from funext (hL.2 d)]
  exact ⟨Finset.measurable_prod _ fun a _ => (hL.1 a d).1.comp (measurable_pi_apply a), fun x =>
    ⟨prod_nonneg fun a _ => ((hL.1 a d).2 _).1, prod_le_one₀ (fun a _ => ((hL.1 a d).2 _).1) fun a _ =>
      ((hL.1 a d).2 _).2⟩⟩

omit [Countable D] [MeasurableSingletonClass D] in
theorem boxed_probs : IsProbabilityMeasure (boxed M grp keep).tapes ∧ IsProbabilityMeasure (boxed M grp keep).play := by
  have := prob_unit
  constructor
  · change IsProbabilityMeasure (Measure.infinitePi fun a : Fin m => (M.stateDist a).prod (volume.restrict (Set.Ico (0 : ℝ) 1)))
    infer_instance
  · change IsProbabilityMeasure (Measure.pi fun j => ((boxed M grp keep).gauss.stateDist j).prod (Measure.dirac ()))
    infer_instance

omit [Countable D] [MeasurableSingletonClass D] in
theorem boxed_chance {g : Fin T → Fin m} (hg : ∀ j a, j ∈ grp a ↔ a = g j) (hs : ∀ a r, 0 < M.spread a r) (hp : M.PiecesOk)
    (hL : Loc M keep) (j : Fin T) (d : D) (x : Fin T → Hold R n Unit) (t : Fin m → State R n) (v : Log T Bool)
    (k : Fin 1) (s : State R n) : (boxed M grp keep).chance j d x t v k s =
      if v = yes T m then ENNReal.ofReal (M.acc d (update t (g j) s)) else 0 := by
  have := (boxed_probs (M := M) (grp := grp) (keep := keep)).1
  have : IsProbabilityMeasure ((boxed M grp keep).coins j) := Measure.dirac.isProbabilityMeasure
  have : IsProbabilityMeasure ((boxed M grp keep).fresh j) := by
    have : ∀ e, IsProbabilityMeasure (Held.gaussState (n := n) ((boxed M grp keep).keyVar j e) ((boxed M grp keep).pieceVar j e)) :=
      fun e => by unfold Held.gaussState; infer_instance
    unfold Held.fresh; infer_instance
  unfold Held.chance
  split_ifs with h
  · have hae : ∀ᵐ p ∂(((boxed M grp keep).fresh j).prod ((boxed M grp keep).coins j)).prod (boxed M grp keep).tapes,
        p.1.1 none = 0 :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae (boxed_fresh j))
    rw [← boxed_tapes (grp := grp) hL, ← one_mul ((boxed M grp keep).tapes _),
      ← measure_univ (μ := ((boxed M grp keep).fresh j).prod ((boxed M grp keep).coins j)), ← Measure.prod_prod]
    refine measure_congr (hae.mono fun p hp0 => propext ?_)
    have e : ∀ a, (if j ∈ (boxed M grp keep).parties a then (boxed M grp keep).fit j s p.1.1 (some a) else t a) =
        update t (g j) s a := fun a => by
      by_cases ha : a = g j
      · subst ha; rw [if_pos (show j ∈ (boxed M grp keep).parties (g j) from (hg _ _).2 rfl), boxed_fit hg hs hp j s _ hp0, update_self]
      · rw [if_neg (show ¬ j ∈ (boxed M grp keep).parties a from fun h => ha ((hg _ _).1 h)), update_of_ne ha]
    change (∃ l, _ ∧ _) ↔ p ∈ Set.univ ×ˢ _
    simp [boxed_passes hL, e, h, see_yes]
  · have e : ∀ s : Set (((Option (Fin m) → State R n) × Unit) × (Fin m → State R n × ℝ)), s = ∅ →
        (((boxed M grp keep).fresh j).prod ((boxed M grp keep).coins j)).prod (boxed M grp keep).tapes s = 0 :=
      fun s hs => by rw [hs, measure_empty]
    refine e _ ?_
    ext p; simp [boxed_passes hL, see_yes, Ne.symm h]

theorem boxed_pass (hL : Loc M keep) : (boxed M grp keep).pass = M.passHonest := by
  have := prob_unit
  have := (boxed_probs (M := M) (grp := grp) (keep := keep)).1
  have := (boxed_probs (M := M) (grp := grp) (keep := keep)).2
  refine (lintegral_data M.data _).trans (congrArg (mean M.data) (funext fun d => ?_))
  have hm : ∀ a, MeasurableSet {q : State R n × ℝ | q.2 < keep a d q.1} := fun a =>
    measurableSet_lt measurable_snd ((hL.1 a d).1.comp measurable_fst)
  have e : {p : (Fin T → Hold R n Unit) × (Fin m → State R n × ℝ) | ∃ l k, (boxed M grp keep).Passes d p.1 p.2 l k} =
      Set.univ ×ˢ Set.pi (univ : Finset (Fin m)) fun a => {q : State R n × ℝ | q.2 < keep a d q.1} := by
    ext p; simp [boxed_passes hL]
  rw [e, Measure.prod_prod, measure_univ, one_mul, Gauss.Model.playDist_honest]
  refine (Measure.infinitePi_pi (fun a : Fin m => (M.stateDist a).prod (volume.restrict (Set.Ico (0 : ℝ) 1)))
    fun a _ => hm a).trans ?_
  simp_rw [hL.2, fun x : Fin m → State R n => ENNReal.ofReal_prod_of_nonneg (s := univ) fun a _ => ((hL.1 a d).2 (x a)).1]
  rw [Gauss.lintegral_pi_prod M.stateDist (f := fun a s => ENNReal.ofReal (keep a d s)) fun a => (hL.1 a d).1.ennreal_ofReal]
  refine prod_congr rfl fun a _ => ?_
  rw [Measure.prod_apply (hm a)]
  exact lintegral_congr fun s => unif_lt ((hL.1 a d).2 s).2

theorem boxed_ok (hL : Loc M keep) : (boxed M grp keep).Ok := by
  have := prob_unit
  refine ⟨⟨⟨PMF.toMeasure.isProbabilityMeasure _, fun _ => Measure.dirac.isProbabilityMeasure,
    fun _ _ _ => measurable_of_countable _⟩, fun a => ?_, fun _ _ => (Set.to_countable _).measurableSet,
    fun _ _ => (Set.to_countable _).measurableSet, fun _ _ b => MeasurableSet.const (true = b), fun a S l b => ?_⟩,
    ⟨fun _ => volume.restrict (Set.Ico 0 1), fun a => ⟨this, rfl⟩⟩, ?_⟩
  · change IsProbabilityMeasure ((M.stateDist a).prod (volume.restrict (Set.Ico (0 : ℝ) 1))); infer_instance
  · have h : Measurable fun p : D × (S → Hold R n Unit) × State R n × ℝ => keep a p.1 p.2.2.1 :=
      measurable_from_prod_countable_right fun d => (hL.1 a d).1.comp measurable_snd.fst
    have h1 := measurableSet_lt measurable_snd.snd.snd h
    cases b
    · convert h1.compl using 1
      ext p; simp [boxed]
    · convert h1 using 1
      ext p; simp [boxed]
  · rintro a i ⟨d, x, γ, t, h⟩
    exact grouped_takes (M := aux T M fun _ => 0) (grp := grp) (keep := fun _ _ _ => 0) (d := d) h

theorem boxed_keyFree {g : Fin T → Fin m} (hg : ∀ j a, j ∈ grp a ↔ a = g j) (hs : ∀ a r, 0 < M.spread a r) (hp : M.PiecesOk)
    (hL : Loc M keep) {ε : ℝ} (hk : M.KeyFreeChecked ε) : (boxed M grp keep).KeyFree ε := by
  intro j
  have := (boxed_probs (M := M) (grp := grp) (keep := keep)).2
  obtain ⟨G, hG, he⟩ := hk (g j)
  refine ⟨fun v _ p => if v = yes T m then G p.1.1 (p.1.2, p.2.2) else 0, fun v _ => ?_, ?_⟩
  · refine Measurable.ite (MeasurableSet.const _) ?_ measurable_const
    have h : Measurable fun p : D × ((Fin m → State R n) × Vec R n) => G p.1 p.2 :=
      measurable_from_prod_countable_right fun d => hG d
    exact h.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.snd))
  rw [boxed_pass hL]
  refine le_trans (le_of_eq ?_) he
  refine (lintegral_data M.data _).trans (congrArg (mean M.data) (funext fun d => ?_))
  rw [Gauss.Model.playDist_honest]
  have hkd : (boxed M grp keep).sums.gauss.keyDist j = M.keyDist (g j) := by
    change (Measure.pi fun rk : Fin R × Fin n => gaussianReal 0 ((boxed M grp keep).sums.spread j rk.1 ^ 2).toNNReal) = _
    rw [boxed_spread hg hs]; rfl
  have hpd : (boxed M grp keep).sums.gauss.pieceDensity j = M.pieceDensity (g j) := by
    funext y
    change ∏ rk : Fin R × Fin n, gaussianPDFReal 0 ((boxed M grp keep).sums.share j rk.1 * M.width rk.1 ^ 2).toNNReal (y rk) = _
    rw [boxed_share hg]; rfl
  refine lintegral_congr fun t => ?_
  rw [hkd]
  refine (lintegral_congr fun x => (lintegral_congr fun u => ?_ : _ = ∫⁻ u, ∫⁻ z,
    ENNReal.ofReal (hell (M.passDensity (g j) d t u z) (G d (t, z))) ∂volume ∂M.keyDist (g j))).trans (by simp)
  rw [tsum_eq_single (yes T m) fun v hv => by simp [Setting.density, boxed_chance hg hs hp hL, hv, hell]]
  simp only [Fin.sum_univ_one, if_true, Setting.density, boxed_chance hg hs hp hL, hpd]
  refine lintegral_congr fun z => ?_
  rw [ENNReal.toReal_ofReal ((hL.testOk d).2 _).1]
  rfl
/-- `m` calls, each of which holds the only key part and piece of its group and runs the local cut. -/
theorem boxed_all {T m : ℕ} (D : Type) [MeasurableSpace D] [Countable D] [MeasurableSingletonClass D] (data : PMF D)
    (c : D → Fin 256 → ℤ) (hc : ∀ d, IsChallenge (c d)) (grp : Fin m → Finset (Fin T)) (g : Fin T → Fin m)
    (hg : ∀ j a, j ∈ grp a ↔ a = g j) (l : ℝ) (hl : 0 ≤ l) (h1 : Gauss.Mldsa65 (Gauss.local65 m data c l))
    (h2 : (Gauss.local65 m data c l).KeyFree (1 / 2 ^ 64)) :
    ∃ P : Held T 11 256 1 D Unit Bool (Fin m) ℝ, P.data = data.toMeasure ∧ (∀ d k, P.chal d k = Gauss.negacyclic (c d)) ∧
      (∀ j r, P.share j r = 0 ∧ P.spread j r = 0) ∧ P.parties = grp ∧
      P.Ok ∧ P.Mldsa65 ∧ P.KeyFree (1 / 2 ^ 64) ∧ P.pass = (Gauss.local65 m data c l).passHonest := by
  set M := Gauss.local65 m data c l
  let keep : Fin m → D → State 11 256 → ℝ := fun a d s =>
    min 1 (l * (Gauss.equal65 m data c 6.3 1.41 fun _ _ => 0).ratio a d s)
  have hL : Loc M keep := ⟨fun a d => ⟨measurable_const.min ((Gauss.Model.measurable_ratio _ a d).const_mul _),
    fun s => ⟨le_min zero_le_one (mul_nonneg hl (Gauss.Model.ratio_nonneg _ a d _)), min_le_left _ _⟩⟩,
    fun _ _ => rfl⟩
  have hs := h1.2.2.2.2.1
  have hp := h1.2.1
  have hk : M.KeyFreeChecked (1 / 2 ^ 64) := fun j => by
    obtain ⟨G, hG, he⟩ := h2 j (fun _ => honest) (fun i => M.allowed_honest i) rfl
    exact ⟨G, hG, he.trans (le_of_eq (by rw [show M.pass (fun _ => honest) = M.passHonest from rfl, max_self]))⟩
  refine ⟨boxed M grp keep, rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, rfl, boxed_ok hL,
    ⟨⟨hp.1, fun _ _ => le_rfl, fun a r => (hp.2.1 a r).le, fun r => by simpa [boxed] using hp.2.2 r, fun j r => ?_⟩, rfl,
      fun d _ => ⟨c d, hc d, rfl⟩, fun j r => ?_, fun j => ?_⟩,
    boxed_keyFree hg hs hp hL hk, boxed_pass hL⟩
  · rw [boxed_share hg]; exact hp.2.1 _ r
  · change 0 < (boxed M grp keep).sums.spread j r
    rw [boxed_spread hg hs]; exact hs _ r
  · have := h1.2.2.2.2.2 (g j)
    rw [← boxed_spread (keep := keep) hg hs] at this
    exact this

/-- Five triples and a pair. -/
def triples (a : Fin 6) : Finset (Fin 17) := {i | i.val / 3 = a.val}

/-- The group of a party. -/
def tripleOf (j : Fin 17) : Fin 6 := ⟨j.val / 3, by omega⟩

/-- Five triples and a pair whose calls hold the terms: all premises, and once in 20 attempts. -/
theorem reach_triples (D : Type) [MeasurableSpace D] [Countable D] [MeasurableSingletonClass D] (data : PMF D)
    (c : D → Fin 256 → ℤ) (hc : ∀ d, IsChallenge (c d)) :
    ∃ P : Held 17 11 256 1 D Unit Bool (Fin 6) ℝ, P.data = data.toMeasure ∧ (∀ d k, P.chal d k = Gauss.negacyclic (c d)) ∧
      (∀ j r, P.share j r = 0 ∧ P.spread j r = 0) ∧ P.parties = triples ∧
      P.Ok ∧ P.Mldsa65 ∧ P.KeyFree (1 / 2 ^ 64) ∧ 1 / ((20 : ℕ) : ℝ≥0∞) ≤ P.pass := by
  have h : Gauss.Mldsa65 (Gauss.local65 6 data c 0.608) ∧ (Gauss.local65 6 data c 0.608).KeyFree (1 / 2 ^ 64) ∧
      1 / ((20 : ℕ) : ℝ≥0∞) ≤ (Gauss.local65 6 data c 0.608).passHonest := by
    refine Gauss.local_ok (s := 105) ?_ hc ?_ ?_ ?_ (Gauss.moment_equal ?_ hc 105 (y₁ := 0.586) (y₂ := 0.4688) (X₁ := 4.05)
      (X₂ := 7.25) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_ <;> norm_num
  obtain ⟨P, a, a', a'', b, c', d, e, f⟩ := boxed_all D data c hc triples tripleOf (by decide) _ (by norm_num) h.1 h.2.1
  exact ⟨P, a, a', a'', b, c', d, e, f ▸ h.2.2⟩

/-- One call among all 17 holds key and nonce: all premises, and a pass with chance at least 4/5. -/
theorem reach_one (D : Type) [MeasurableSpace D] [Countable D] [MeasurableSingletonClass D] (data : PMF D)
    (c : D → Fin 256 → ℤ) (hc : ∀ d, IsChallenge (c d)) :
    ∃ P : Held 17 11 256 1 D Unit Bool (Fin 1) ℝ, P.data = data.toMeasure ∧ (∀ d k, P.chal d k = Gauss.negacyclic (c d)) ∧
      (∀ j r, P.share j r = 0 ∧ P.spread j r = 0) ∧ P.parties = (fun _ => univ) ∧
      P.Ok ∧ P.Mldsa65 ∧ P.KeyFree (1 / 2 ^ 64) ∧ ENNReal.ofReal (4 / 5) ≤ P.pass := by
  obtain ⟨h1, h2, h3⟩ := Gauss.Model.localCut (M := Gauss.local65 1 data c 0.82) (Gauss.piecesOk_equal (by norm_num))
    (g := 0.82) (s := 250) (ε := 1 / 2 ^ 64) (μ := 3.63 ^ 5 * 6.1 ^ 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ => rfl) (Gauss.moment_equal (by norm_num) hc 250 (y₁ := 0.611) (y₂ := 0.5009) (X₁ := 3.63) (X₂ := 6.1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (Gauss.error_le (by norm_num) (by positivity) (by norm_num))
  obtain ⟨P, a, a', a'', b, c', d, e, f⟩ := boxed_all (T := 17) D data c hc (fun _ => univ) (fun _ => 0) (by decide) _ (by norm_num)
    (Gauss.mldsa65_equal (by norm_num) hc h1) h2
  refine ⟨P, a, a', a'', b, c', d, e, f ▸ le_trans ?_ h3⟩
  rw [pow_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)

end LowerBounds.Reject.Talk.Held
