import LowerBounds.Reject.Talk.Witness.Opening
import LowerBounds.Reject.Talk.Witness.Mldsa
import LowerBounds.Reject.Talk.Main
import LowerBounds.Reject.Talk.Open.Statement
/-! # The proof must simulate the transcript

The parties run the joint cut in the open. Each opens its ratio and a private coin on the circle, step by step. The
attempt passes once the messages show that twice the distance of the coins' sum from 0 lies below `g` times the product
of the ratios. One party's coin makes the sum uniform, so the attempt passes with chance `min 1 (g ∏ ratio)` even given
the other parties' coins. The responses alone then have a key-free simulation, and the protocol passes far more often
than `AttemptsMldsa65` allows. So in honest play, for some party, transcript and response together have none at that error. The protocol never rejects: an attempt that does not pass
talks forever, which the model allows. -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory ProbabilityTheory Real Function Set
open LowerBounds.Reject.Gauss (Vec State hell negacyclic width65 equal65 moment_equal lintegral_pi_prod cut_bounds)
open scoped ENNReal NNReal

variable {T R n J : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω]

/-- A mean over honest play, with party `j`'s state and coins drawn afresh. -/
theorem lintegral_play (S : Setting T R n J D Ω) (hS : S.Ok) (j : Fin T) {φ : (Fin T → Hold R n Ω) → ℝ≥0∞}
    (hφ : Measurable φ) : ∫⁻ x, φ x ∂S.play =
      ∫⁻ x, ∫⁻ s, ∫⁻ ω, φ (update x j (s, ω)) ∂S.coins j ∂S.gauss.stateDist j ∂S.play := by
  have := hS.2.1
  have e := Gauss.lintegral_update (fun i => (S.gauss.stateDist i).prod (S.coins i)) j
    ((S.gauss.stateDist j).prod (S.coins j)) hφ
  rw [update_eq_self] at e
  refine e.trans ((lintegral_lintegral_swap (f := fun x a => φ (update x j a))
    (hφ.comp measurable_update').aemeasurable).symm.trans (lintegral_congr fun x => ?_))
  exact lintegral_prod _ (hφ.comp (measurable_update x)).aemeasurable

/-- The tuples of ratios and coins with which the joint cut at level `g` passes. -/
def jointSet (T : ℕ) (g : ℝ) : Set (Fin T → ℝ × UnitAddCircle) := {v | 2 * ‖∑ i, (v i).2‖ < g * ∏ i, (v i).1}

theorem isOpen_jointSet (g : ℝ) : IsOpen (jointSet T g) := isOpen_lt (by fun_prop) (by fun_prop)

theorem volume_near (c : UnitAddCircle) (a : ℝ) : volume {ω : UnitAddCircle | 2 * ‖ω + c‖ < a} = ENNReal.ofReal (min 1 a) := by
  have e : {ω : UnitAddCircle | 2 * ‖ω + c‖ < a} = Metric.ball (-c) (a / 2) := by
    ext ω; rw [mem_ball_iff_norm, sub_neg_eq_add, lt_div_iff₀' two_pos]; rfl
  rw [e, ← measure_congr AddCircle.closedBall_ae_eq_ball, AddCircle.volume_closedBall, mul_div_cancel₀ _ two_ne_zero]

instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- The joint cut at level `g`, run in the open. -/
def openCut (hT : 0 < T) (S : Setting T R n 1 D UnitAddCircle) (g : ℝ) : Plain T R n 1 D UnitAddCircle ℕ :=
  opening hT S (fun j d p => (S.gauss.ratio j (S.chal d 0) p.1, p.2)) (jointSet T g)

variable {hT : 0 < T} {S : Setting T R n 1 D UnitAddCircle} {g : ℝ}

theorem measurable_ratio (hS : S.Ok) (j : Fin T) :
    Measurable fun p : D × State R n => S.gauss.ratio j (S.chal p.1 0) p.2 := by
  have hm : Measurable fun p : D × State R n => S.gauss.mul (S.chal p.1 0) p.2.1 :=
    Measurable.of_eval fun rk => Finset.measurable_sum _ fun k _ =>
      ((hS.2.2 0 rk.2 k).comp measurable_fst).mul ((measurable_pi_apply _).comp measurable_snd.fst)
  have hp := S.gauss.measurable_pieceDensity j
  exact (hp.comp (measurable_snd.snd.add hm)).div (hp.comp measurable_snd.snd)

/-- The level at which the others' ratios leave party `j`'s ratio to be cut. -/
def restLevel (S : Setting T R n 1 D UnitAddCircle) (g : ℝ) (j : Fin T) (d : D) (x : Fin T → Hold R n UnitAddCircle) :
    ℝ := g * ∏ i ∈ Finset.univ.erase j, S.gauss.ratio i (S.chal d 0) (x i).1

theorem level_update (j : Fin T) (d : D) (x : Fin T → Hold R n UnitAddCircle) (s : State R n) (ω : UnitAddCircle) :
    g * ∏ i, S.gauss.ratio i (S.chal d 0) (update x j (s, ω) i).1 =
      restLevel S g j d x * S.gauss.ratio j (S.chal d 0) s := by
  rw [Gauss.Model.prod_update (fun i (a : Hold R n UnitAddCircle) => S.gauss.ratio i (S.chal d 0) a.1) x j (s, ω),
    ← mul_assoc, restLevel]

theorem chance_openCut (hu : S.coins = fun _ => volume) (j : Fin T) (d : D) (x : Fin T → Hold R n UnitAddCircle)
    (k : Fin 1) (s : State R n) : S.coins j {ω | ∃ tr, (openCut hT S g).Passes d (update x j (s, ω)) tr k} =
      ENNReal.ofReal (min 1 (restLevel S g j d x * S.gauss.ratio j (S.chal d 0) s)) := by
  rw [hu, ← volume_near (∑ i ∈ Finset.univ.erase j, (x i).2)]
  congr 1; ext ω
  have e : ∑ i, (update x j (s, ω) i).2 = ω + ∑ i ∈ Finset.univ.erase j, (x i).2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), update_self]
    exact congrArg (ω + ·) (Finset.sum_congr rfl fun i hi => by rw [update_of_ne (Finset.ne_of_mem_erase hi)])
  refine (passes_opening (isOpen_jointSet g) d _ k).trans ?_
  simp only [mem_ofPred_eq, jointSet, e, level_update]

theorem measurable_ratio_hold (j : Fin T) (d : D) :
    Measurable fun a : Hold R n UnitAddCircle => S.gauss.ratio j (S.chal d 0) a.1 :=
  (S.gauss.measurable_ratio j _).comp measurable_fst

theorem measurable_ratios (d : D) :
    Measurable fun x : Fin T → Hold R n UnitAddCircle => ∏ j, S.gauss.ratio j (S.chal d 0) (x j).1 :=
  Finset.measurable_prod _ fun j _ => (measurable_ratio_hold j d).comp (measurable_pi_apply j)

/-- A moment of the product of the ratios is the product of the parties' moments. -/
theorem moment_ratios (hS : S.Ok) (d : D) (m : ℕ) :
    ∫⁻ x, ENNReal.ofReal ((∏ j, S.gauss.ratio j (S.chal d 0) (x j).1) ^ m) ∂S.play =
      ∏ j, ∫⁻ a, ENNReal.ofReal (S.gauss.ratio j (S.chal d 0) a ^ m) ∂S.gauss.stateDist j := by
  have hco := hS.2.1
  have h1 : ∀ j, Measurable fun a : Hold R n UnitAddCircle => ENNReal.ofReal (S.gauss.ratio j (S.chal d 0) a.1 ^ m) :=
    fun j => ((measurable_ratio_hold j d).pow_const m).ennreal_ofReal
  have h2 : ∀ j, Measurable fun a : State R n => ENNReal.ofReal (S.gauss.ratio j (S.chal d 0) a ^ m) :=
    fun j => ((S.gauss.measurable_ratio j _).pow_const m).ennreal_ofReal
  simp_rw [← Finset.prod_pow, ENNReal.ofReal_prod_of_nonneg fun j _ => pow_nonneg (S.gauss.ratio_nonneg j _ _) m]
  exact (lintegral_pi_prod _ h1).trans (Finset.prod_congr rfl fun j _ => measurePreserving_fst.lintegral_comp (h2 j))

theorem pass_openCut (hS : S.Ok) (hu : S.coins = fun _ => volume) : (openCut hT S g).pass =
    ∫⁻ d, ∫⁻ x, ENNReal.ofReal (min 1 (g * ∏ j, S.gauss.ratio j (S.chal d 0) (x j).1)) ∂S.play ∂S.data := by
  have hco := hS.2.1
  refine lintegral_congr fun d => ?_
  have e : {x | ∃ tr k, (openCut hT S g).Passes d x tr k} = {x | ∃ tr, (openCut hT S g).Passes d x tr 0} := by
    ext x; exact ⟨fun ⟨tr, k, h⟩ => ⟨tr, Subsingleton.elim k 0 ▸ h⟩, fun ⟨tr, h⟩ => ⟨tr, 0, h⟩⟩
  have hv : Measurable fun (x : Fin T → Hold R n UnitAddCircle) (i : Fin T) =>
      (S.gauss.ratio i (S.chal d 0) (x i).1, (x i).2) := Measurable.of_eval fun i =>
    ((measurable_ratio_hold i d).comp (measurable_pi_apply i)).prodMk (measurable_pi_apply i).snd
  have hm : MeasurableSet {x | ∃ tr, (openCut hT S g).Passes d x tr 0} := by
    convert hv (isOpen_jointSet g).measurableSet using 1
    ext x; exact passes_opening (isOpen_jointSet g) d x 0
  have hc : Measurable fun x : Fin T → Hold R n UnitAddCircle =>
      ENNReal.ofReal (min 1 (g * ∏ j, S.gauss.ratio j (S.chal d 0) (x j).1)) :=
    (measurable_const.min ((measurable_ratios d).const_mul g)).ennreal_ofReal
  change S.play _ = _
  rw [e, ← lintegral_indicator_one hm, lintegral_play S hS ⟨0, hT⟩ (measurable_one.indicator hm),
    lintegral_play S hS ⟨0, hT⟩ hc]
  refine lintegral_congr fun x => lintegral_congr fun a => ?_
  simp only [level_update, lintegral_const, measure_univ, mul_one]
  rw [← chance_openCut (hT := hT) hu ⟨0, hT⟩ d x 0 a]
  have hup : Measurable fun ω : UnitAddCircle => update x ⟨0, hT⟩ (a, ω) :=
    (measurable_update x).comp measurable_prodMk_left
  exact lintegral_indicator_one (hup hm)

theorem measurable_restLevel (hS : S.Ok) (j : Fin T) :
    Measurable fun p : D × (Fin T → Hold R n UnitAddCircle) × Vec R n => restLevel S g j p.1 p.2.1 := by
  refine Measurable.const_mul (Finset.measurable_prod _ fun i _ => ?_) g
  have h1 : Measurable fun p : D × (Fin T → Hold R n UnitAddCircle) × Vec R n => (p.1, (p.2.1 i).1) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd.fst).fst
  have h2 := (measurable_ratio hS i).comp h1
  exact h2

/-- **The joint cut, run in the open**, is a plain protocol, its responses have a key-free simulation, and it passes
often. -/
theorem cut_open (hS : S.Ok) (hu : S.coins = fun _ => volume) (h : S.gauss.PiecesOk) {μ ε : ℝ} {s : ℕ} (hg : 0 ≤ g)
    (hs : 0 < s) (hε : 0 ≤ ε) (hμ0 : 0 ≤ μ)
    (hμ : ∀ j d, ∫⁻ x, ENNReal.ofReal (S.gauss.ratio j (S.chal d 0) x ^ (s + 1)) ∂S.gauss.stateDist j ≤ ENNReal.ofReal μ)
    (he : g ^ (s + 1) * μ ^ T / (exp 1 * s) ^ 2 ≤ ε * (g - g ^ (s + 1) * μ ^ T)) :
    (openCut hT S g).Ok ∧ (openCut hT S g).ResponseKeyFree ε ∧
      ENNReal.ofReal (g - g ^ (s + 1) * μ ^ T) ≤ (openCut hT S g).pass := by
  have hco := hS.2.1
  have hda := hS.1
  have r0 : ∀ j d a, 0 ≤ S.gauss.ratio j (S.chal d 0) a := fun j d => S.gauss.ratio_nonneg j _
  have pm := measurable_ratios (S := S)
  have cut := fun d => cut_bounds S.play (pm d) (fun x => Finset.prod_nonneg fun j _ => r0 j d _) (μ := μ ^ T) hg hs
    (by positivity) (by
      have := moment_ratios hS d 1
      simp only [pow_one] at this
      exact this.trans (Finset.prod_eq_one fun j _ => S.gauss.ratio_mean j _ h)) (by
      rw [moment_ratios hS d, ENNReal.ofReal_pow hμ0]
      exact (Finset.prod_le_prod' fun j _ => hμ j d).trans (by simp))
  have hpass := pass_openCut (hT := hT) (g := g) hS hu
  have hf : ∀ j, Measurable fun p : D × Hold R n UnitAddCircle => (S.gauss.ratio j (S.chal p.1 0) p.2.1, p.2.2) := by
    intro j
    have h1 : Measurable fun p : D × Hold R n UnitAddCircle => (p.1, p.2.1) := measurable_fst.prodMk measurable_snd.fst
    have h2 := (measurable_ratio hS j).comp h1
    exact h2.prodMk measurable_snd.snd
  refine ⟨ok_opening hS hf, fun j => ⟨fun _ _ p => 1 * restLevel S g j p.1 p.2.1 * S.gauss.pieceDensity j p.2.2,
      fun _ _ => ((measurable_restLevel hS j).const_mul 1).mul
        ((S.gauss.measurable_pieceDensity j).comp measurable_snd.snd), ?_⟩, ?_⟩
  · rw [hpass, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun d => ?_
    have l0 : ∀ x a, 0 ≤ min 1 (restLevel S g j d x * S.gauss.ratio j (S.chal d 0) a) := fun x a =>
      le_min zero_le_one (mul_nonneg (mul_nonneg hg (Finset.prod_nonneg fun i _ => r0 i d _)) (r0 j d a))
    have e : ∀ x, ∫⁻ u, ∑' _ : Unit, ∑ k, ∫⁻ z, ENNReal.ofReal (hell (S.density j (S.chal d k)
        (fun s => S.coins j {ω | ∃ tr, (openCut hT S g).Passes d (update x j (s, ω)) tr k}) u z)
          (1 * restLevel S g j d x * S.gauss.pieceDensity j z)) ∂volume ∂S.gauss.keyDist j =
        ENNReal.ofReal 1 * ∫⁻ a, ENNReal.ofReal (hell (min 1 (restLevel S g j d x * S.gauss.ratio j (S.chal d 0) a))
          (restLevel S g j d x * S.gauss.ratio j (S.chal d 0) a)) ∂S.gauss.stateDist j := fun x => by
      refine Eq.trans (lintegral_congr fun u => ?_) (Gauss.Model.error_at
        (M := {S.gauss with acc := fun _ y => 1 * min 1 (restLevel S g j d x * S.gauss.ratio j (S.chal d 0) (y j))})
        h j (S.chal d 0) (fun _ => 0) zero_le_one (g := restLevel S g j d x) fun a => by simp only [update_self]; rfl)
      simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, Setting.density, chance_openCut hu,
        ENNReal.toReal_ofReal (l0 x _), Gauss.Model.passDensity, update_self, one_mul]
      rfl
    refine (lintegral_congr e).trans_le (le_trans (le_of_eq ?_) ((cut d).2.trans ((ENNReal.ofReal_le_ofReal he).trans ?_)))
    · rw [lintegral_play S hS j (Gauss.measurable_hell (measurable_const.min ((pm d).const_mul g)) ((pm d).const_mul g))]
      simp only [level_update, lintegral_const, measure_univ, mul_one, ENNReal.ofReal_one, one_mul]
      rfl
    · rw [ENNReal.ofReal_mul hε]; exact mul_le_mul_right (cut d).1 _
  · rw [hpass]
    exact le_trans (by simp) (lintegral_mono (f := fun _ => ENNReal.ofReal (g - g ^ (s + 1) * μ ^ T)) fun d => (cut d).1)

/-- `T` parties with equal pieces, key parts at the hard pair `(1.41, 6.3)` and coins on the circle. -/
def circle65 (T : ℕ) (data : Measure D) (c : D → Fin 256 → ℤ) : Setting T 11 256 1 D UnitAddCircle where
  data := data
  chal d _ := negacyclic (c d)
  width := width65
  share _ _ := 1 / T
  spread _ r := if r.val < 5 then 6.3 else 1.41
  coins _ := volume

/-- The joint cut at level `g`, run in the open, meets the premises of the counts with `ResponseKeyFree` in the place of
`KeyFree`, and passes at least once in `N` attempts. -/
def OpenOk (T : ℕ) (hT : 0 < T) (data : Measure D) (c : D → Fin 256 → ℤ) (g : ℝ) (N : ℕ) : Prop :=
  (openCut hT (circle65 T data c) g).Ok ∧ Mldsa65 (circle65 T data c) ∧
    (openCut hT (circle65 T data c) g).ResponseKeyFree (1 / 2 ^ 64) ∧
      1 / (N : ℝ≥0∞) ≤ (openCut hT (circle65 T data c) g).pass

theorem open_ok {data : Measure D} [IsProbabilityMeasure data] {c : D → Fin 256 → ℤ} (hT : 0 < T) (hm : Measurable c)
    (hc : ∀ d, IsChallenge (c d)) {g μ : ℝ} {s N : ℕ} (hg : 0 ≤ g) (hs : 0 < s) (hμ0 : 0 ≤ μ)
    (hμ : ∀ d j, ∫⁻ x, ENNReal.ofReal ((equal65 T (PMF.pure ()) (fun _ => c d) 6.3 1.41 fun _ _ => 0).ratio j () x ^ (s + 1))
      ∂(equal65 T (PMF.pure ()) (fun _ => c d) 6.3 1.41 fun _ _ => 0).stateDist j ≤ ENNReal.ofReal μ)
    (he : g ^ (s + 1) * μ ^ T / (2.7182818283 * s) ^ 2 ≤ 1 / 2 ^ 64 * (g - g ^ (s + 1) * μ ^ T)) (hN : 0 < N)
    (hp : 1 / (N : ℝ) ≤ g - g ^ (s + 1) * μ ^ T) : OpenOk T hT data c g N := by
  obtain ⟨h1, h2, h3⟩ := cut_open (hT := hT) (S := circle65 T data c)
    ⟨‹_›, fun _ => inferInstanceAs (IsProbabilityMeasure volume),
      (ok_setting65 (T := T) (data := data) (ρ₁ := 0) (ρ₂ := 0) hm).2.2⟩ rfl
    (pieces_setting65 (data := data) (c := c) (ρ₁ := 6.3) (ρ₂ := 1.41) hT) hg hs
    (by norm_num) hμ0 (fun j d => hμ d j) (Gauss.error_le hs (by positivity) he)
  exact ⟨h1, mldsa65_setting65 (data := data) hT hc, h2, (Gauss.one_div_le_ofReal hN hp).trans h3⟩

/-- If the proof had to simulate the responses alone, the joint cut run in the open would pass once in 5, 11 and 22
attempts at 9, 13 and 17 parties, where the bounds are 66, 1,500 and 60,000. In honest play, for some party,
transcript and response together have no such simulation at that error. -/
theorem control_open (data : Measure D) [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ) (hm : Measurable c)
    (hc : ∀ d, IsChallenge (c d)) :
    (OpenOk 9 (by norm_num) data c 0.2032 5 ∧
      ¬(openCut (by norm_num) (circle65 9 data c) 0.2032).KeyFree (1 / 2 ^ 64)) ∧
    (OpenOk 13 (by norm_num) data c 0.0988 11 ∧
      ¬(openCut (by norm_num) (circle65 13 data c) 0.0988).KeyFree (1 / 2 ^ 64)) ∧
    (OpenOk 17 (by norm_num) data c 0.0474 22 ∧
      ¬(openCut (by norm_num) (circle65 17 data c) 0.0474).KeyFree (1 / 2 ^ 64)) := by
  have h : OpenOk 9 (by norm_num) data c 0.2032 5 ∧ OpenOk 13 (by norm_num) data c 0.0988 11 ∧
      OpenOk 17 (by norm_num) data c 0.0474 22 := by
    refine ⟨open_ok (data := data) (g := 0.2032) (s := 43) _ hm hc ?_ ?_ ?_ (fun d j => moment_equal ?_ (fun _ => hc d) 43
        (y₁ := 0.8944) (y₂ := 0.8645) (X₁ := 1.339) (X₂ := 1.463) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ j ()) ?_ ?_ ?_,
      open_ok (data := data) (g := 0.0988) (s := 31) _ hm hc ?_ ?_ ?_ (fun d j => moment_equal ?_ (fun _ => hc d) 31
        (y₁ := 0.92) (y₂ := 0.8974) (X₁ := 1.244) (X₂ := 1.327) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ j ()) ?_ ?_ ?_,
      open_ok (data := data) (g := 0.0474) (s := 24) _ hm hc ?_ ?_ ?_ (fun d j => moment_equal ?_ (fun _ => hc d) 24
        (y₁ := 0.9367) (y₂ := 0.9188) (X₁ := 1.187) (X₂ := 1.248) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ j ()) ?_ ?_ ?_⟩ <;> norm_num
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a1, a2, a3⟩ := attemptsMldsa65 D UnitAddCircle ℕ
  refine ⟨⟨h1, fun k => ?_⟩, ⟨h2, fun k => ?_⟩, h3, fun k => ?_⟩
  · have := h1.2.2.2.trans (a1 _ h1.1 h1.2.1 k)
    rw [one_div, one_div, ENNReal.inv_le_inv] at this; norm_num at this
  · have := h2.2.2.2.trans (a2 _ h2.1 h2.2.1 k)
    rw [one_div, one_div, ENNReal.inv_le_inv] at this; norm_num at this
  · have := h3.2.2.2.trans (a3 _ h3.1 h3.2.1 k)
    rw [one_div, one_div, ENNReal.inv_le_inv] at this; norm_num at this

end LowerBounds.Reject.Talk
