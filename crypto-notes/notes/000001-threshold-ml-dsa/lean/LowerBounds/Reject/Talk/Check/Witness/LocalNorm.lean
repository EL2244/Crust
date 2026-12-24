import LowerBounds.Reject.Talk.Check.Witness.Norm
import LowerBounds.Reject.Talk.Check.Witness.Local
/-! # The local cut followed by ML-DSA-65's norm bound is a local test with a check and has a key-free proof -/
noncomputable section
namespace LowerBounds.Reject.Talk.Check
open MeasureTheory ProbabilityTheory Real Function Set
open LowerBounds.Reject.Gauss (Vec State hell moment_equal local65)
open scoped ENNReal NNReal
variable {T R n : ℕ} {D : Type}

/-- A test followed by a check on the responses. -/
def thenCheck (M : Gauss.Model T R n D) (C : Set (Fin T → Vec R n)) : Gauss.Model T R n D :=
  {M with acc := fun d x => C.indicator (fun _ => M.acc d x) fun j => (x j).2 + M.mul d (x j).1}

theorem keyFree_thenCheck (M : Gauss.Model T R n D) {C : Set (Fin T → Vec R n)} (hC : MeasurableSet C) {ε₀ ε : ℝ}
    (hk : M.KeyFreeChecked ε₀)
    (h : ENNReal.ofReal ε₀ * M.passHonest ≤ ENNReal.ofReal ε * (thenCheck M C).passHonest) :
    (thenCheck M C).KeyFreeChecked ε := by
  classical
  intro j
  obtain ⟨G, hG, he⟩ := hk j
  refine ⟨fun d p => if update (fun i => (p.1 i).2 + M.mul d (p.1 i).1) j p.2 ∈ C then G d p else 0,
    fun d => Measurable.ite ?_ (hG d) measurable_const, le_trans ?_ (he.trans h)⟩
  · have h1 : Measurable fun p : (Fin T → State R n) × Vec R n => fun i => (p.1 i).2 + M.mul d (p.1 i).1 :=
      Measurable.of_eval fun i => (measurable_response M d).comp ((measurable_pi_apply i).comp measurable_fst)
    exact (measurable_update'.comp (h1.prodMk measurable_snd)) hC
  · refine ENNReal.tsum_le_tsum fun d => mul_le_mul_right (lintegral_mono fun x => lintegral_mono fun u =>
      lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_) _
    have e : (thenCheck M C).passDensity j d x u z =
        if update (fun i => (x i).2 + M.mul d (x i).1) j z ∈ C then M.passDensity j d x u z else 0 := by
      change M.pieceDensity j (z - M.mul d u) * C.indicator (fun _ => M.acc d (update x j (u, z - M.mul d u)))
        (fun i => (update x j (u, z - M.mul d u) i).2 + M.mul d (update x j (u, z - M.mul d u) i).1) = _
      rw [update_response, Set.indicator_apply]
      split_ifs
      · rfl
      · simp
    rw [e]
    beta_reduce
    split_ifs
    · rfl
    · simp only [hell, sub_self]; simpa using sq_nonneg _

theorem lintegral_split {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) {ρ : X → Y} (hρ : Measurable ρ)
    {C : Set Y} (hC : MeasurableSet C) (a : X → ℝ) :
    ∫⁻ x, ENNReal.ofReal (a x) ∂μ = ∫⁻ x, ENNReal.ofReal (C.indicator (fun _ => a x) (ρ x)) ∂μ +
      ∫⁻ x, ENNReal.ofReal (Cᶜ.indicator (fun _ => a x) (ρ x)) ∂μ := by
  have e : ∀ {C : Set Y}, MeasurableSet C → ∫⁻ x, ENNReal.ofReal (C.indicator (fun _ => a x) (ρ x)) ∂μ =
      ∫⁻ x in ρ ⁻¹' C, ENNReal.ofReal (a x) ∂μ := fun {C} hC => by
    rw [← lintegral_indicator (hρ hC)]
    refine lintegral_congr fun x => ?_
    by_cases hx : ρ x ∈ C <;> simp [Set.indicator, hx]
  rw [e hC, e hC.compl, preimage_compl, lintegral_add_compl _ (hρ hC)]

theorem coins_out (S : Setting T R n 1 Unit ℝ) (hu : S.coins = fun _ => uniform)
    (keep : Fin T → Unit → State R n → ℝ) (hk : ∀ i, Measurable (keep i ())) (h0 : ∀ i s, 0 ≤ keep i () s)
    (h1 : ∀ i s, keep i () s ≤ 1) (c : Matrix (Fin n) (Fin n) ℝ) {N : Set (Fin T → Vec R n)} (hN : MeasurableSet N) :
    ∫⁻ x, ENNReal.ofReal (Nᶜ.indicator (fun _ => ∏ i, keep i () (x i)) fun j => (x j).2 + S.gauss.mul c (x j).1)
      ∂Measure.pi S.gauss.stateDist = S.play {x | (∀ i, x i ∈ keeps keep i ()) ∧ resp S c x ∉ N} := by
  have mp := measurePreserving_arrowProdEquivProdArrow (State R n) ℝ (Fin T) S.gauss.stateDist fun _ => uniform
  let ρ : (Fin T → State R n) → Fin T → Vec R n := fun x j => (x j).2 + S.gauss.mul c (x j).1
  have hρ : Measurable ρ := Measurable.of_eval fun i => (measurable_one_resp (S := S) _).comp (measurable_pi_apply i)
  let W : Set ((Fin T → State R n) × (Fin T → ℝ)) := {q | (∀ i, q.2 i ≤ keep i () (q.1 i)) ∧ ρ q.1 ∉ N}
  have hW : MeasurableSet W := by
    refine MeasurableSet.inter ?_ ((hρ.comp measurable_fst) hN.compl)
    change MeasurableSet {q : (Fin T → State R n) × (Fin T → ℝ) | ∀ i, q.2 i ≤ keep i () (q.1 i)}
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le ((measurable_pi_apply i).comp measurable_snd)
      ((hk i).comp ((measurable_pi_apply i).comp measurable_fst))
  rw [Setting.play, hu]
  change _ = Measure.pi (fun i => (S.gauss.stateDist i).prod uniform)
    (MeasurableEquiv.arrowProdEquivProdArrow (State R n) ℝ (Fin T) ⁻¹' W)
  rw [mp.measure_preimage hW.nullMeasurableSet, Measure.prod_apply hW]
  refine lintegral_congr fun x => ?_
  change ENNReal.ofReal (Nᶜ.indicator (fun _ => ∏ i, keep i () (x i)) (ρ x)) = _
  by_cases hx : ρ x ∈ N
  · have : Prod.mk x ⁻¹' W = ∅ := by ext ω; simp [W, hx]
    rw [this, indicator_of_notMem (by simpa using hx)]; simp
  · have : Prod.mk x ⁻¹' W = univ.pi fun i => {ω | ω ≤ keep i () (x i)} := by ext ω; simp [W, hx]
    rw [this, indicator_of_mem (by simpa using hx), Measure.pi_pi, ENNReal.ofReal_prod_of_nonneg fun i _ => h0 i _]
    exact Finset.prod_congr rfl fun i _ => (uniform_le (h1 i _)).symm

theorem fail_states (data : PMF D) (c : D → Fin 256 → ℤ) {g : ℝ} (hg : 0 ≤ g) (d : D) :
    ∫⁻ x, ENNReal.ofReal ((normBound 17)ᶜ.indicator (fun _ => (local65 17 data c g).acc d x)
      fun j => (x j).2 + (local65 17 data c g).mul d (x j).1) ∂Measure.pi (local65 17 data c g).stateDist ≤
        ENNReal.ofReal (0.34 * g ^ 17) := by
  have f := fail_le (D := Unit) (data := .dirac ()) (c := fun _ => c d) (g := g) measurable_const hg ()
  have hS : (setting65 17 (Measure.dirac ()) (fun _ : Unit => c d) 6.3 1.41).Ok := ok_setting65 measurable_const
  rw [← coins_out _ rfl _ (fun i => (measurable_cutKeep hS g i).comp measurable_prodMk_left)
    (fun i s => le_min zero_le_one (mul_nonneg hg (Gauss.Model.ratio_nonneg _ i _ _))) (fun i s => min_le_left _ _) _
    (measurableSet_normBound 17)] at f
  exact f

/-- At 17 parties the local cut followed by the norm bound 524,092 is a local test with a check, has a key-free proof in
honest play and passes at least once in 3,500,000 attempts. -/
theorem witness_local_norm (data : PMF D) (c : D → Fin 256 → ℤ) (hc : ∀ d, IsChallenge (c d)) :
    let M := thenCheck (local65 17 data c 0.423) (normBound 17)
    M.PiecesOk ∧ Gauss.HardKeys M ∧ LocalThenCheck M ∧ M.KeyFreeChecked (1 / 2 ^ 64) ∧
      1 / ((3500000 : ℕ) : ℝ≥0∞) ≤ M.passHonest := by
  intro M
  obtain ⟨h1, h2, h3⟩ := Gauss.Model.localCut (M := local65 17 data c 0.423) (g := 0.423) (s := 63)
    (μ := 4.243 ^ 5 * 7.828 ^ 6) (ε := 0.65 / 2 ^ 64) (Gauss.piecesOk_equal (by norm_num)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun _ _ => rfl) (moment_equal (by norm_num) hc 63 (y₁ := 0.5751) (y₂ := 0.4549)
      (X₁ := 4.243) (X₂ := 7.828) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) (Gauss.error_le (by norm_num) (by norm_num) (by norm_num))
  have hM := Gauss.mldsa65_equal (by norm_num) hc h1
  have ha : (local65 17 data c 0.423).passHonest ≤ M.passHonest + ENNReal.ofReal (0.34 * 0.423 ^ 17) := by
    have e : ENNReal.ofReal (0.34 * 0.423 ^ 17) = ∑' d, data d * ENNReal.ofReal (0.34 * 0.423 ^ 17) := by
      rw [ENNReal.tsum_mul_right, data.tsum_coe, one_mul]
    rw [e]
    simp only [Gauss.Model.passHonest, Gauss.Model.pass, Gauss.Model.playDist_honest, Common.mean]
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun d => le_trans (mul_le_mul_right ?_ (data d)) (mul_add _ _ _).le
    rw [lintegral_split _ (ρ := fun (x : Fin 17 → State 11 256) (j : Fin 17) => (x j).2 + (local65 17 data c 0.423).mul d (x j).1) (Measurable.of_eval fun i =>
      (measurable_response _ d).comp (measurable_pi_apply i)) (measurableSet_normBound 17)]
    exact add_le_add le_rfl (fail_states data c (by norm_num) d)
  have f1 : (local65 17 data c 0.423).passHonest ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (Gauss.Model.pass_le_one h1 (local65 17 data c 0.423).allowed_honest)
  obtain ⟨l, hl, hacc⟩ := Gauss.local65_local 17 data c (g := 0.423) (by norm_num)
  have hL : LocalThenCheck M := ⟨l, fun _ => normBound 17, hl, fun _ => measurableSet_normBound 17, fun d x => by
    rw [← hacc]; rfl⟩
  have hle : M.passHonest ≤ (local65 17 data c 0.423).passHonest :=
    ENNReal.tsum_le_tsum fun d => mul_le_mul_right (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by
        change (normBound 17).indicator (fun _ => (local65 17 data c 0.423).acc d x) _ ≤ _
        exact Set.indicator_apply_le' (fun _ => le_rfl) fun _ => ((h1 d).2 x).1)) _
  have f2 : M.passHonest ≠ ∞ := ne_top_of_le_ne_top f1 hle
  rw [← ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_le_iff_le_toReal f1] at h3
  rw [← ENNReal.ofReal_toReal f1, ← ENNReal.ofReal_toReal f2, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at ha
  have h4 : (0.34 : ℝ) * 0.423 ^ 17 ≤ 0.35 * (0.423 - 0.423 ^ (63 + 1) * (4.243 ^ 5 * 7.828 ^ 6)) ^ 17 := by norm_num
  have h5 : 1 / ((3500000 : ℕ) : ℝ) ≤
      (0.423 - 0.423 ^ (63 + 1) * (4.243 ^ 5 * 7.828 ^ 6)) ^ 17 - 0.34 * 0.423 ^ 17 := by norm_num
  refine ⟨hM.2.1, hM.2.2.2.2, hL, keyFree_thenCheck _ (measurableSet_normBound 17) h2.checked ?_, ?_⟩
  · change _ ≤ _ * M.passHonest
    rw [← ENNReal.ofReal_toReal f1, ← ENNReal.ofReal_toReal f2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [← ENNReal.ofReal_toReal f2]
    exact Gauss.one_div_le_ofReal (by norm_num) (by linarith)

end LowerBounds.Reject.Talk.Check
