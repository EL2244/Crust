import LowerBounds.Reject.AnyLaw.Covariance.Statement
import LowerBounds.Reject.Talk.Witness.Mldsa
/-! # Gaussian parties in the model for any density

A Gaussian model and a Gaussian plain protocol are cases of the model for pieces of any density, with no last
check. Their chances of a pass and their key-free proofs carry over. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Covariance
open MeasureTheory ProbabilityTheory Real Function
open LowerBounds.Reject.Gauss (Vec State hell)
open scoped ENNReal NNReal

variable {T R n : ℕ} {D E Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω]

theorem hell_toNNReal (a b : ℝ) : hell a (b.toNNReal : ℝ) = hell a b := by
  rcases le_total 0 b with h | h
  · rw [Real.coe_toNNReal _ h]
  · rw [Real.toNNReal_of_nonpos h, hell, hell, sqrt_eq_zero_of_nonpos h]; simp

/-- The parties of a Gaussian model, with the data `data`, the challenge `M.chal (e d)` and no check. -/
def gaussParties (M : Gauss.Model T R n E) (data : Measure D) (e : D → E) : Parties T D (Vec R n) (Vec R n) where
  vol := volume
  data := data
  key := M.keyDist
  shift d := M.mul (e d)
  piece j _ y := (M.pieceDensity j y).toNNReal
  keep _ _ := 1
  cap _ _ := 1

variable {M : Gauss.Model T R n E} {data : Measure D} {e : D → E}

theorem pieceDist_gauss (h : M.PiecesOk) (j : Fin T) (d : D) : (gaussParties M data e).pieceDist j d = M.pieceDist j :=
  (Gauss.pi_density (fun rk : Fin R × Fin n => M.pieceVar j rk.1) fun i => M.pieceVar_ne j h i.1).symm

theorem stateDist_gauss (h : M.PiecesOk) (j : Fin T) (d : D) : (gaussParties M data e).stateDist j d = M.stateDist j := by
  rw [Parties.stateDist, pieceDist_gauss h]; rfl

theorem ok_gauss [IsProbabilityMeasure data] (h : M.PiecesOk) (hm : ∀ a b, Measurable fun d => M.chal (e d) a b) :
    (gaussParties M data e).Ok := by
  refine ⟨⟨inferInstanceAs (SigmaFinite (volume : Measure (Vec R n))),
    inferInstanceAs ((volume : Measure (Vec R n)).IsAddRightInvariant)⟩, inferInstanceAs (IsProbabilityMeasure data),
    fun j => inferInstanceAs (IsProbabilityMeasure (M.keyDist j)), fun j => ⟨?_, fun d => ?_⟩, ?_, measurable_const,
    measurable_const, fun _ _ => le_rfl, fun _ _ => le_rfl⟩
  · exact ((M.measurable_pieceDensity j).comp measurable_snd).real_toNNReal
  · have e1 := congrArg (· Set.univ) (pieceDist_gauss (data := data) (e := e) h j d)
    simpa [Parties.pieceDist] using e1
  · change Measurable fun p : D × Vec R n => M.mul (e p.1) p.2
    exact Measurable.of_eval fun rk => Finset.measurable_sum _ fun k _ =>
      ((hm rk.2 k).comp measurable_fst).mul ((measurable_pi_apply _).comp measurable_snd)

theorem density_gauss (j : Fin T) (d : D) (q : State R n → ℝ) (u z : Vec R n) :
    (gaussParties M data e).density j d q u z = M.pieceDensity j (z - M.mul (e d) u) * q (u, z - M.mul (e d) u) := by
  simp only [Parties.density, gaussParties, Real.coe_toNNReal _ (M.pieceDensity_nonneg j _)]

/-! ## Tests -/

/-- A Gaussian model on countable data, as a test. -/
def ofGauss (M : Gauss.Model T R n D) : Test T D (Vec R n) (Vec R n) where
  toParties := gaussParties M M.data.toMeasure id
  acc d x := (M.acc d x).toNNReal

section
variable [Countable D] [MeasurableSingletonClass D] {M : Gauss.Model T R n D}

theorem lintegral_toMeasure (p : PMF D) (f : D → ℝ≥0∞) : ∫⁻ d, f d ∂p.toMeasure = Common.mean p f := by
  rw [lintegral_countable']
  exact tsum_congr fun d => by rw [p.toMeasure_apply_singleton d (measurableSet_singleton d), mul_comm]

theorem ok_ofGauss (ht : M.TestOk) (h : M.PiecesOk) : (ofGauss M).Ok :=
  ⟨ok_gauss h fun _ _ => measurable_of_countable _,
    measurable_from_prod_countable_right fun d => (ht d).1.real_toNNReal,
    fun d x => Real.toNNReal_le_one.2 ((ht d).2 x).2⟩

omit [Countable D] [MeasurableSingletonClass D] in
theorem playDist_ofGauss (h : M.PiecesOk) (B : Fin T → D → Set (State R n)) (d : D) :
    (ofGauss M).playDist B d = M.playDist B d := by
  simp only [Test.playDist, Gauss.Model.playDist, ofGauss, stateDist_gauss h]

theorem pass_ofGauss (h : M.PiecesOk) (B : Fin T → D → Set (State R n)) : (ofGauss M).pass B = M.pass B := by
  refine (lintegral_toMeasure _ _).trans (congrArg _ (funext fun d => ?_))
  rw [playDist_ofGauss h]
  exact lintegral_congr fun x => by simp [Test.both, ofGauss, gaussParties, ENNReal.ofReal]

theorem simError_ofGauss (ht : M.TestOk) (h : M.PiecesOk) (j : Fin T) (B : Fin T → D → Set (State R n))
    (G : D → (Fin T → State R n) × Vec R n → ℝ) :
    (ofGauss M).simError j B (fun p => (G p.1 p.2).toNNReal) = M.simError j B G := by
  refine (lintegral_toMeasure _ _).trans (congrArg _ (funext fun d => ?_))
  rw [playDist_ofGauss h]
  refine lintegral_congr fun x => lintegral_congr fun u => lintegral_congr fun z => ?_
  rw [hell_toNNReal]
  congr 2
  refine (density_gauss j d _ u z).trans ?_
  simp [Test.both, ofGauss, gaussParties, Gauss.Model.passDensity, ((ht d).2 _).1]

theorem keyFree_ofGauss (ht : M.TestOk) (h : M.PiecesOk) {ε : ℝ} (hk : M.KeyFree ε) : (ofGauss M).KeyFree ε := by
  intro j B hB hj
  obtain ⟨G, hG, hb⟩ := hk j B (fun i d => ⟨measurable_prodMk_left (hB i).1, by
    have := (hB i).2 d; rwa [ofGauss, stateDist_gauss h] at this⟩) hj
  refine ⟨fun p => (G p.1 p.2).toNNReal, measurable_from_prod_countable_right fun d => (hG d).real_toNNReal, ?_⟩
  rwa [simError_ofGauss ht h, Test.passHonest, pass_ofGauss h, pass_ofGauss h]

theorem keyFreeChecked_ofGauss (ht : M.TestOk) (h : M.PiecesOk) {ε : ℝ} (hk : M.KeyFreeChecked ε) :
    (ofGauss M).KeyFreeChecked ε := by
  intro j
  obtain ⟨G, hG, hb⟩ := hk j
  refine ⟨fun p => (G p.1 p.2).toNNReal, measurable_from_prod_countable_right fun d => (hG d).real_toNNReal, ?_⟩
  rw [simError_ofGauss ht h, Test.passHonest, pass_ofGauss h]
  exact hb

end

/-! ## Plain protocols -/

/-- A Gaussian plain protocol with one challenge. -/
def ofTalk (P : Talk.Plain T R n 1 D Ω Msg) : Plain T D (Vec R n) (Vec R n) Ω Msg where
  toParties := gaussParties P.gauss P.data fun d => P.chal d 0
  coins := P.coins
  next := P.next
  send := P.send
  verdict d tr := decide (P.verdict d tr = some 0)

variable {P : Talk.Plain T R n 1 D Ω Msg}

theorem run_ofTalk (d : D) (x : Fin T → Talk.Hold R n Ω) (t : ℕ) : (ofTalk P).run d x t = P.run d x t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Plain.run, Talk.Plain.run, ih]; rfl

theorem passes_ofTalk (d : D) (x : Fin T → Talk.Hold R n Ω) (tr : List Msg) :
    (ofTalk P).Passes d x tr ↔ P.Passes d x tr 0 := by
  simp only [Plain.Passes, Talk.Plain.Passes, run_ofTalk]
  simp [ofTalk]

theorem ok_ofTalk (hP : P.Ok) (h : P.gauss.PiecesOk) : (ofTalk P).Ok := by
  have := hP.1.1
  refine ⟨ok_gauss h (hP.1.2.2 0), hP.1.2.1, hP.2.1, fun tr => ?_, hP.2.2.2⟩
  simpa [ofTalk] using hP.2.2.1 tr (some 0)

theorem play_ofTalk (h : P.gauss.PiecesOk) (d : D) : (ofTalk P).play d = P.play := by
  simp only [Plain.play, Talk.Setting.play, ofTalk, stateDist_gauss h]

theorem pass_ofTalk (h : P.gauss.PiecesOk) : (ofTalk P).pass = P.pass := by
  refine lintegral_congr fun d => ?_
  rw [play_ofTalk h]
  simp only [passes_ofTalk, Fin.exists_fin_one]
  simp [ofTalk, gaussParties]

theorem keyFree_ofTalk (h : P.gauss.PiecesOk) {ε : ℝ} (hk : P.KeyFree ε) : (ofTalk P).KeyFree ε := by
  intro j
  obtain ⟨G, hG, hb⟩ := hk j
  refine ⟨fun tr p => (G tr 0 p).toNNReal, fun tr => (hG tr 0).real_toNNReal, ?_⟩
  rw [pass_ofTalk h]
  refine le_trans (le_of_eq (lintegral_congr fun d => ?_)) hb
  rw [play_ofTalk h]
  refine lintegral_congr fun x => lintegral_congr fun u => tsum_congr fun tr => ?_
  rw [Fin.sum_univ_one]
  refine lintegral_congr fun z => ?_
  rw [hell_toNNReal]
  congr 2
  refine (density_gauss j d _ u z).trans ?_
  simp only [Plain.chance, passes_ofTalk]
  simp [ofTalk, gaussParties, Talk.Setting.density, Talk.Plain.chance, Measure.real]

end LowerBounds.Reject.AnyLaw.Covariance
