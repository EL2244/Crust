import LowerBounds.Nonce.Offset.Proof.Bound
/-! # Witness and control

One coefficient, the offset 0, and a test that passes exactly inside the window. With a key part of width 0 all premises hold,
and an attempt passes more often than not. With a wide key part all premises but the simulation hold, and the bound fails. No witness at the size of
the second block is given. -/
noncomputable section
namespace LowerBounds.Nonce.Offset.Witness
open MeasureTheory ProbabilityTheory Real Set Function Common LowerBounds.Reject.Gauss
open scoped ENNReal NNReal

/-- The offset 0 and the window `w`. -/
def centre (w : ℝ) : Offsets 1 1 Unit := ⟨fun _ => .dirac 0, fun _ => .dirac 0, fun _ => w⟩
/-- The states at which the shown term lies inside the window. -/
def good (w : ℝ) : Set (Fin 1 → State 1 1) := {x | ∀ i, |(x 0).2 i + (x 0).1 i| < w}
/-- A term of width 1, a key part of width `a`, the challenge 1, and the window as the test. -/
def plain (a w : ℝ) : Model 1 1 1 Unit := ⟨.pure (), fun _ => 1, fun _ => 1, fun _ _ => 1, fun _ _ => a, fun _ => (good w).indicator 1⟩

variable (a w : ℝ)
theorem good_meas : MeasurableSet (good w) := by
  simp only [good, setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt (by fun_prop) measurable_const
theorem mul_eq (u) : (plain a w).mul () u = u := funext fun i => by
  simp [Model.mul, plain, Subsingleton.elim i (0, 0)]
theorem pi_dirac : (Measure.pi fun _ : Fin 1 × Fin 1 => Measure.dirac (0 : ℝ)) = .dirac 0 :=
  Measure.pi_eq fun s hs => by
    simp only [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Measure.dirac_apply' _ (hs _), Fintype.prod_prod_type,
      Fin.prod_univ_one, indicator]
    congr 1
    exact propext ⟨fun h => h _ trivial, fun h i _ => Subsingleton.elim (0, 0) i ▸ h⟩

theorem premises : (plain a w).TestOk ∧ (plain a w).PiecesOk ∧ (plain a w).ChallengesOk 1 ∧ (centre w).Inside (plain a w) ∧
    (centre w).Spread (plain a w) 1 := by
  refine ⟨fun _ => ⟨measurable_one.indicator (good_meas w), fun x => ?_⟩, ⟨fun _ => one_pos, fun _ _ => one_pos, by simp [plain]⟩,
    fun _ => ⟨by simp [plain], fun v => by simp [plain]⟩, fun _ x => ?_, fun _ => Measure.dirac.isProbabilityMeasure,
    fun _ => Measure.dirac.isProbabilityMeasure, fun g _ => ?_⟩
  · by_cases h : x ∈ good w <;> simp [plain, h]
  · by_cases h : x ∈ good w
    · rw [mul_eq, Offsets.lands, centre, Measure.dirac_apply_of_mem (by simpa [good] using h)]
      simp [plain, h]
    · simp [plain, h]
  · simp only [centre, pi_dirac, mean_const, one_mul, le_refl]

theorem often : ∃ w, 1 / 2 < (plain a w).passHonest := by
  let P := Measure.pi (plain a 0).stateDist
  have e : ∀ w, (plain a w).passHonest = P (good w) := fun w => by
    rw [Model.passHonest, Model.pass, show (plain a w).data = PMF.pure () from rfl, mean_pure, Model.playDist_honest,
      ← lintegral_indicator_one (good_meas w)]
    exact lintegral_congr fun x => by by_cases h : x ∈ good w <;> simp [plain, h]
  have lim := tendsto_measure_iUnion_atTop (μ := P) (s := fun k : ℕ => good k) fun k l h x hx i =>
    (hx i).trans_le (Nat.cast_le.2 h)
  rw [show ⋃ k : ℕ, good k = univ from eq_univ_of_forall fun x => by
    obtain ⟨k, hk⟩ := exists_nat_gt |(x 0).2 (0, 0) + (x 0).1 (0, 0)|
    exact mem_iUnion.2 ⟨k, fun i => Subsingleton.elim (0, 0) i ▸ hk⟩, measure_univ] at lim
  obtain ⟨k, hk⟩ := (lim.eventually (lt_mem_nhds (show (1 / 2 : ℝ≥0∞) < 1 by norm_num))).exists
  exact ⟨k, (e k).symm ▸ hk⟩

/-- All premises hold, with no error, and an attempt passes with chance above 1/2. -/
theorem met : ∃ w, (plain 0 w).TestOk ∧ (plain 0 w).PiecesOk ∧ (plain 0 w).ChallengesOk 1 ∧ (centre w).Inside (plain 0 w) ∧
    (centre w).Spread (plain 0 w) 1 ∧ (∀ ε, (plain 0 w).KeyFreeChecked ε) ∧ 1 / 2 < (plain 0 w).passHonest := by
  obtain ⟨w, hw⟩ := often 0
  obtain ⟨h1, h2, h3, h4, h5⟩ := premises 0 w
  have e : Measurable fun p : (Fin 1 → State 1 1) × Reject.Gauss.Vec 1 1 => ((p.1, (0 : Reject.Gauss.Vec 1 1)), p.2) :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  refine ⟨w, h1, h2, h3, h4, h5, fun ε j => ?_, hw⟩
  have : (plain 0 w).keyDist j = .dirac 0 := by simp [Model.keyDist, plain, pi_dirac]
  generalize plain 0 w = M at h1 this
  refine ⟨fun d p => M.passDensity j d p.1 0 p.2, fun d => ?_, ?_⟩
  · have := (Model.measurable_passDensity j d h1).comp e
    exact this
  · simp only [Model.simError, this, lintegral_dirac, hell, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, ENNReal.ofReal_zero, lintegral_const, zero_mul, mean_const, zero_le]

/-- Control: with a key part of width 1,000 the other premises hold, and the bound at `χ = 8`, `t = ρ = s = 1` fails. -/
theorem simulation_needed : ∃ w, (plain 1000 w).TestOk ∧ (plain 1000 w).PiecesOk ∧ (plain 1000 w).ChallengesOk 1 ∧
    (centre w).Inside (plain 1000 w) ∧ (centre w).Spread (plain 1000 w) 1 ∧
    ¬ (plain 1000 w).passHonest ≤ ENNReal.ofReal (exp (-(1 * 1)) / (1 - gain (1 / 2 ^ 64) 8) ^ 2) *
      ((1 * ∏ r, (centre w).share (plain 1000 w) r 1 ^ 1) ^ (1 / (1 : ℕ) : ℝ) + ENNReal.ofReal (exp (1 * 1 ^ 2) *
        ∏ r, (1 + 2 * ((plain 1000 w).spread 0 r ^ 2 / (plain 1000 w).pieceVar 0 r) * 1 ^ 2 * 1) ^ (-((1 : ℕ) / (2 * 1)) : ℝ))) := by
  obtain ⟨w, hw⟩ := often 1000
  obtain ⟨h1, h2, h3, h4, h5⟩ := premises 1000 w
  refine ⟨w, h1, h2, h3, h4, h5, fun h => hw.not_ge (h.trans ?_)⟩
  have s : (centre w).share (plain 1000 w) 0 1 ≤ ENNReal.ofReal 1 := by
    simpa [Offsets.share, centre] using prob_le_one
  have g := gain_eight
  have q : (0.98 : ℝ) ≤ (1 - gain (1 / 2 ^ 64) 8) ^ 2 := le_trans (by norm_num)
    (pow_le_pow_left₀ (by norm_num) (show (0.990662 : ℝ) ≤ _ by linarith) 2)
  have t : (1 + 2 * 1000 ^ 2 : ℝ) ^ (-(1 / 2) : ℝ) ≤ 1 / 1000 := by
    rw [rpow_neg (by norm_num), ← sqrt_eq_rpow, one_div]
    exact inv_anti₀ (by norm_num) (le_sqrt_of_sq_le (by norm_num))
  simp only [Fin.prod_univ_one, pow_one, one_mul, mul_one, Nat.cast_one, div_one, ENNReal.rpow_one, one_pow,
    show (plain 1000 w).spread 0 0 = 1000 from rfl, show ((plain 1000 w).pieceVar 0 0 : ℝ) = 1 by simp [Model.pieceVar, plain]]
  refine (mul_le_mul_right (add_le_add_left s _) _).trans ?_
  rw [← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul (by positivity),
    show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : exp (-1) * exp 1 = 1 := by rw [← exp_add]; simp
  have e1 : exp (-1) ≤ 0.37 := by
    have := exp_one_gt_d9; nlinarith [exp_pos (-1 : ℝ)]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith), mul_add, ← mul_assoc, e]
  linarith

end LowerBounds.Nonce.Offset.Witness
