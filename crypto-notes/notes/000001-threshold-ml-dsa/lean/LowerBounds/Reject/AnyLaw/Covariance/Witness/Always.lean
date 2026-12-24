import LowerBounds.Reject.AnyLaw.Covariance.Witness.Maps
/-! # Tests that always pass

With no check, the test that always passes and the protocol with no message pass with chance 1. Their error is the mean
Hellinger distance between a piece's density and its shift. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Covariance
open MeasureTheory ProbabilityTheory Real Function
open LowerBounds.Reject.Gauss (Vec State hell)
open scoped ENNReal NNReal

variable {T : ℕ} {D U G : Type} [MeasurableSpace D] [MeasurableSpace U] [MeasurableSpace G] [AddCommGroup G]

/-- The test that always passes. -/
def always (P : Parties T D U G) : Test T D U G where
  toParties := P
  acc _ _ := 1

/-- The protocol with no message that always passes. -/
def silent (P : Parties T D U G) : Plain T D U G Unit Unit where
  toParties := P
  coins _ := Measure.dirac ()
  next _ _ := none
  send _ _ _ _ := ()
  verdict _ _ := true

/-- Each piece's density lies within `ε` of its shift, in the mean over key parts. -/
def Close (P : Parties T D U G) (ε : ℝ) : Prop :=
  ∀ j d, ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hell (P.piece j d (z - P.shift d u)) (P.piece j d z)) ∂P.vol ∂P.key j ≤
    ENNReal.ofReal ε

variable {P : Parties T D U G}

theorem prob_state (hP : P.Ok) (j : Fin T) (d : D) : IsProbabilityMeasure (P.stateDist j d) := by
  have := hP.2.2.1 j
  have : IsProbabilityMeasure (P.pieceDist j d) := ⟨by simpa [Parties.pieceDist] using (hP.2.2.2.1 j).2 d⟩
  unfold Parties.stateDist; infer_instance

theorem allowed_univ {M : Test T D U G} (hP : M.toParties.Ok) (j : Fin T) : M.Allowed j fun _ => Set.univ :=
  ⟨by simp, fun d => by have := prob_state hP j d; simp⟩

/-- A key-free proof under free inputs covers honest play. -/
theorem checked_of_free {M : Test T D U G} (hP : M.toParties.Ok) {ε : ℝ} (h : M.KeyFree ε) : M.KeyFreeChecked ε := fun j => by
  simpa only [Test.passHonest, max_self] using h j (fun _ _ => Set.univ) (allowed_univ hP) rfl

theorem prob_play {M : Test T D U G} (hP : M.toParties.Ok) {B : Fin T → D → Set (U × G)} (hB : ∀ i, M.Allowed i (B i))
    (d : D) : IsProbabilityMeasure (M.playDist B d) := by
  have := fun i => prob_state hP i d
  have : ∀ i, IsProbabilityMeasure (M.stateDist i d)[|B i d] := fun i => cond_isProbabilityMeasure ((hB i).2 d)
  unfold Test.playDist; infer_instance

theorem ok_always (hP : P.Ok) : (always P).Ok := ⟨hP, measurable_const, fun _ _ => le_rfl⟩

theorem pass_always (hP : P.Ok) (hk : ∀ d z, P.keep d z = 1) : (always P).passHonest = 1 := by
  have := hP.2.1
  have := prob_play (M := always P) hP (allowed_univ hP)
  have e : ∀ d x, (always P).both d x = 1 := fun d x => by simp [Test.both, always, hk]
  have : IsProbabilityMeasure (always P).data := hP.2.1
  simp [Test.passHonest, Test.pass, e]

theorem keyFree_always (hP : P.Ok) (hk : ∀ d z, P.keep d z = 1) {ε : ℝ} (h : Close P ε) : (always P).KeyFree ε := by
  intro j B hB _
  have := prob_play (M := always P) hP hB
  have : IsProbabilityMeasure (always P).data := hP.2.1
  have e : ∀ d x, (always P).both d x = 1 := fun d x => by simp [Test.both, always, hk]
  refine ⟨fun p => P.piece j p.1 p.2.2, (hP.2.2.2.1 j).1.comp (measurable_fst.prodMk measurable_snd.snd), ?_⟩
  refine le_trans ?_ (mul_le_mul_right (le_max_left _ _) _)
  rw [pass_always hP hk, mul_one]
  refine (lintegral_mono fun d => (lintegral_mono fun x => ?_).trans_eq (lintegral_const (ENNReal.ofReal ε))).trans (by simp)
  simp only [Parties.density, e, NNReal.coe_one, mul_one]
  exact h j d

omit [AddCommGroup G] in
theorem passes_silent (d : D) (x : Fin T → (U × G) × Unit) (tr : List Unit) : (silent P).Passes d x tr ↔ tr = [] := by
  have h : ∀ t, (silent P).run d x t = [] := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => rw [Plain.run]; exact ih
  simp [Plain.Passes, h, eq_comm, show ∀ tr, (silent P).next d tr = none from fun _ => rfl,
    show ∀ tr, (silent P).verdict d tr = true from fun _ => rfl]

theorem ok_silent (hP : P.Ok) : (silent P).Ok :=
  ⟨hP, fun _ => inferInstanceAs (IsProbabilityMeasure (Measure.dirac ())), fun _ a => MeasurableSet.const (none = a),
    fun _ => MeasurableSet.const (true = true), fun _ _ m => MeasurableSet.const (() = m)⟩

theorem prob_silent (hP : P.Ok) (d : D) : IsProbabilityMeasure ((silent P).play d) := by
  have : ∀ j, IsProbabilityMeasure ((silent P).stateDist j d) := fun j => prob_state hP j d
  have := (ok_silent hP).2.1
  unfold Plain.play; infer_instance

theorem pass_silent (hP : P.Ok) (hk : ∀ d z, P.keep d z = 1) : (silent P).pass = 1 := by
  have := prob_silent hP
  have : IsProbabilityMeasure (silent P).data := hP.2.1
  have e : ∀ d z, (silent P).keep d z = 1 := hk
  simp [Plain.pass, passes_silent, e]

theorem keyFree_silent (hP : P.Ok) (hk : ∀ d z, P.keep d z = 1) {ε : ℝ} (h : Close P ε) : (silent P).KeyFree ε := by
  intro j
  have := prob_silent hP
  have : IsProbabilityMeasure (silent P).data := hP.2.1
  have := (ok_silent hP).2.1 j
  have e : ∀ d z, (silent P).keep d z = 1 := hk
  refine ⟨fun tr p => if tr = [] then P.piece j p.1 p.2.2 else 0, fun tr => ?_, ?_⟩
  · beta_reduce
    split_ifs
    exacts [(hP.2.2.2.1 j).1.comp (measurable_fst.prodMk measurable_snd.snd), measurable_const]
  rw [pass_silent hP hk, mul_one]
  refine (lintegral_mono fun d => (lintegral_mono fun x => ?_).trans_eq (lintegral_const (ENNReal.ofReal ε))).trans (by simp)
  refine le_trans (le_of_eq (lintegral_congr fun u => ?_)) (h j d)
  rw [tsum_eq_single [] fun tr ht => by simp [Parties.density, Plain.chance, passes_silent, ht, hell]]
  simp only [Parties.density, Plain.chance, passes_silent, e]
  simp [silent]

/-! ## Gaussian pieces -/

theorem hell_one_le {t : ℝ} (ht : 0 ≤ t) : hell 1 t + 2 * t ≤ t ^ 2 + 1 := by
  have h := sq_sqrt ht
  have h0 := sqrt_nonneg t
  rw [hell, sqrt_one]
  generalize √t = a at h h0
  subst h
  nlinarith [mul_nonneg (sq_nonneg (1 - a)) (add_nonneg (sq_nonneg a) h0)]

/-- If the ratio of the key-free density to the true one has mean square at most `1 + ε`, the shift moves a Gaussian
piece by at most `ε`. -/
theorem close_gauss {R n : ℕ} {E : Type} {M : Gauss.Model T R n E} {data : Measure D} {e : D → E} (h : M.PiecesOk) {ε : ℝ}
    (hε : 0 ≤ ε) (hμ : ∀ j d, ∫⁻ s, ENNReal.ofReal (M.ratio j (e d) s ^ (1 + 1)) ∂M.stateDist j ≤ ENNReal.ofReal (1 + ε)) :
    Close (gaussParties M data e) ε := fun j d => by
  have hr := M.measurable_ratio j (e d)
  have r0 := M.ratio_nonneg j (e d)
  have hm : Measurable fun a => ENNReal.ofReal (hell 1 (M.ratio j (e d) a)) := Gauss.measurable_hell measurable_const hr
  have hb := M.measurable_back (e d)
  have e1 : ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hell (M.pieceDensity j (z - M.mul (e d) u)) (M.pieceDensity j z)) ∂volume
      ∂M.keyDist j = ∫⁻ a, ENNReal.ofReal (hell 1 (M.ratio j (e d) a)) ∂M.stateDist j := by
    rw [M.lintegral_stateDist j (e d) h hm, lintegral_lintegral_swap (μ := volume) (ν := M.keyDist j)
      (f := fun z u => ENNReal.ofReal (M.pieceDensity j (z - M.mul (e d) u)) * ENNReal.ofReal
        (hell 1 (M.ratio j (e d) (u, z - M.mul (e d) u))))
      (((M.measurable_pieceDensity j).comp hb.snd).ennreal_ofReal.mul (hm.comp hb)).aemeasurable]
    refine lintegral_congr fun u => lintegral_congr fun z => ?_
    have hp := M.pieceDensity_nonneg j (z - M.mul (e d) u)
    rw [← ENNReal.ofReal_mul hp, ← Gauss.hell_mul hp, M.density_mul_ratio j (e d) h z u, mul_one]
  have e2 : ∫⁻ a, ENNReal.ofReal (hell 1 (M.ratio j (e d) a)) ∂M.stateDist j + 2 ≤ ENNReal.ofReal ε + 2 := by
    calc _ = ∫⁻ a, ENNReal.ofReal (hell 1 (M.ratio j (e d) a)) + 2 * ENNReal.ofReal (M.ratio j (e d) a)
          ∂M.stateDist j := by
          rw [lintegral_add_left hm, lintegral_const_mul _ hr.ennreal_ofReal, M.ratio_mean j (e d) h, mul_one]
      _ ≤ ∫⁻ a, ENNReal.ofReal (M.ratio j (e d) a ^ (1 + 1)) + 1 ∂M.stateDist j := lintegral_mono fun a => by
          have h1 : 0 ≤ hell 1 (M.ratio j (e d) a) := sq_nonneg _
          have := ENNReal.ofReal_le_ofReal (hell_one_le (r0 a))
          rwa [ENNReal.ofReal_add h1 (by linarith [r0 a]), ENNReal.ofReal_add (sq_nonneg _) zero_le_one,
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_one] at this
      _ ≤ _ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
          refine (add_le_add_left (hμ j d) _).trans_eq ?_
          rw [ENNReal.ofReal_add zero_le_one hε, ENNReal.ofReal_one, add_comm 1, add_assoc, one_add_one_eq_two]
  simp only [gaussParties, Real.coe_toNNReal _ (M.pieceDensity_nonneg j _)]
  rw [e1]
  exact (ENNReal.add_le_add_iff_right ENNReal.ofNat_ne_top).1 e2

end LowerBounds.Reject.AnyLaw.Covariance
