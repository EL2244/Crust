import LowerBounds.Reject.AnyLaw.Covariance.Witness.Gauss
/-! # Three premises of the counts cannot be dropped

Without the bound on covariances, without hard key parts or without a key-free proof, the test that always passes and
the protocol with no message meet every other premise of the three counts, and pass with chance 1. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Covariance
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Gauss (Vec State negacyclic width65 Hard)
open scoped ENNReal NNReal

/-- Equal Gaussian pieces of a nonce of widths `σ`, key parts of deviations `ρ`, and ML-DSA-65 challenges as data. -/
def flat (T : ℕ) (σ ρ : Fin 11 → ℝ) : Gauss.Model T 11 256 {c : Fin 256 → ℤ // IsChallenge c} where
  data := PMF.pure ⟨fun k => if k.val < 49 then 1 else 0, by unfold IsChallenge; decide +kernel⟩
  chal c := negacyclic c.1
  width := σ
  share _ _ := 1 / T
  spread _ := ρ
  acc _ _ := 1

theorem pieces_flat {T : ℕ} (hT : 0 < T) {σ ρ : Fin 11 → ℝ} (hσ : ∀ r, 0 < σ r) : (flat T σ ρ).PiecesOk := by
  have : (0 : ℝ) < T := by exact_mod_cast hT
  exact ⟨hσ, fun j r => one_div_pos.2 this, fun r => sum_inv_le T⟩

theorem width65_pos (r : Fin 11) : 0 < width65 r := by unfold width65; split_ifs <;> norm_num

theorem ok_flat {T : ℕ} (hT : 0 < T) {σ ρ : Fin 11 → ℝ} (hσ : ∀ r, 0 < σ r) {D : Type} [MeasurableSpace D]
    (data : Measure D) [IsProbabilityMeasure data] {c : D → Fin 256 → ℤ} (hm : Measurable c)
    (hc : ∀ d, IsChallenge (c d)) : (gaussParties (flat T σ ρ) data fun d => ⟨c d, hc d⟩).Ok := by
  refine ok_gauss (pieces_flat hT hσ) fun a b => ?_
  have h : Measurable fun d => (c d (a - b) : ℝ) :=
    (measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp ((measurable_pi_apply _).comp hm)
  simp only [flat, negacyclic]
  split_ifs
  exacts [h, h.neg]

/-- A shift that is `2^45` times shorter than the piece moves it by at most `2^-64`. -/
theorem close_flat {T : ℕ} (hT : 0 < T) {σ ρ : Fin 11 → ℝ} (hσ : ∀ r, 0 < σ r)
    (h : ∀ r, ρ r ^ 2 / (1 / T * σ r ^ 2) ≤ 1 / 2 ^ 90) {D : Type} [MeasurableSpace D] (data : Measure D)
    (e : D → {c : Fin 256 → ℤ // IsChallenge c}) : Close (gaussParties (flat T σ ρ) data e) (1 / 2 ^ 64) := by
  refine close_gauss (pieces_flat hT hσ) (by norm_num) fun j d => ?_
  have hy : ∀ r, 1 - 1 / 2 ^ 77 ≤ 1 - (((1 : ℕ) : ℝ) ^ 2 + (1 : ℕ)) * ((flat T σ ρ).spread j r ^ 2 /
      ((flat T σ ρ).share j r * (flat T σ ρ).width r ^ 2)) * 49 ^ 2 := fun r => by
    have := h r
    simp only [flat, Nat.cast_one]
    linarith
  refine (Gauss.Model.ratio_moment _ j (e d) (pieces_flat hT hσ) (by norm_num)
    (Gauss.short_equal (T := T) (data := (flat T σ ρ).data) (c := Subtype.val) (ρ₁ := 0) (ρ₂ := 0) (acc := fun _ _ => 0)
      fun d => d.2) 1 fun r => by linarith [hy r]).trans (ENNReal.ofReal_le_ofReal ?_)
  refine (prod_le_prod₀ (g := fun _ => 1 + 1 / 2 ^ 70) (fun r _ => rpow_nonneg (le_trans (by norm_num) (hy r)) _)
    fun r _ => Gauss.rpow_le_of_pow (by norm_num) (hy r) (by norm_num) (by norm_num)).trans ?_
  rw [prod_const, card_univ, Fintype.card_fin]; norm_num

theorem equal_flat {T : ℕ} (hT : 0 < T) {ρ : Fin 11 → ℝ} {D : Type} [MeasurableSpace D] (data : Measure D)
    (e : D → {c : Fin 256 → ℤ // IsChallenge c}) (j : Fin T) (d : D) :
    Equal T ((gaussParties (flat T width65 ρ) data e).pieceDist j d) :=
  (pieceDist_gauss (pieces_flat hT width65_pos) j d).symm ▸ equal_gauss (pieces_flat hT width65_pos) rfl (fun _ _ => rfl) j

/-- Control: with pieces of a nonce of width `2^50`, a test and a plain protocol meet every premise of the counts but the
bounds on covariances and traces, and always pass. -/
theorem control_wide (T : ℕ) (hT : 0 < T) (hT' : T ≤ 17) (D : Type) [MeasurableSpace D] (data : Measure D)
    [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ) (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) :
    ∃ (M : Test T D (Vec 11 256) (Vec 11 256)) (P : Plain T D (Vec 11 256) (Vec 11 256) Unit Unit),
      P.toParties = M.toParties ∧ M.data = data ∧ M.Ok ∧ P.Ok ∧ Mldsa65 M.toParties (fun d => negacyclic (c d)) ∧
      M.KeyFree (1 / 2 ^ 64) ∧ M.KeyFreeChecked (1 / 2 ^ 64) ∧ P.KeyFree (1 / 2 ^ 64) ∧ M.passHonest = 1 ∧ P.pass = 1 := by
  have hσ : ∀ r : Fin 11, (0 : ℝ) < (fun _ => 2 ^ 50) r := fun _ => by norm_num
  have h0 := ok_flat hT (ρ := blocks 6.3 1.41) hσ data hm hc
  have h1 := close_flat hT (ρ := blocks 6.3 1.41) hσ (fun r => by
    have t0 : (0 : ℝ) < T := by exact_mod_cast hT
    have t1 : (T : ℝ) ≤ 17 := by exact_mod_cast hT'
    rw [one_div_mul_eq_div, div_div_eq_mul_div, div_le_iff₀ (by norm_num)]
    unfold blocks; split_ifs <;> linarith) data fun d => ⟨c d, hc d⟩
  have h2 := keyFree_always h0 (fun _ _ => rfl) h1
  exact ⟨always _, silent _, rfl, rfl, ok_always h0, ok_silent h0, mldsa65_gauss hc (fun _ => rfl) fun _ => rfl, h2,
    checked_of_free h0 h2, keyFree_silent h0 (fun _ _ => rfl) h1, pass_always h0 fun _ _ => rfl,
    pass_silent h0 fun _ _ => rfl⟩

/-- Control: with key parts of deviation `2^-50`, a test and a plain protocol meet every premise of the counts but the
hardness of key parts, and always pass. -/
theorem control_narrow (T : ℕ) (hT : 0 < T) (hT' : T ≤ 17) (D : Type) [MeasurableSpace D] (data : Measure D)
    [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ) (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) :
    ∃ (M : Test T D (Vec 11 256) (Vec 11 256)) (P : Plain T D (Vec 11 256) (Vec 11 256) Unit Unit),
      P.toParties = M.toParties ∧ M.data = data ∧ M.Ok ∧ P.Ok ∧ M.vol = volume ∧
      (∀ d, ChallengeOk 49 (negacyclic (c d)) ∧ M.shift d = mul (negacyclic (c d))) ∧
      (∀ j, M.key j = keyDist 256 (blocks (1 / 2 ^ 50) (1 / 2 ^ 50))) ∧ Narrow M.toParties ∧
      FixedSplit M.toParties (fun d => negacyclic (c d)) ∧
      M.KeyFree (1 / 2 ^ 64) ∧ M.KeyFreeChecked (1 / 2 ^ 64) ∧ P.KeyFree (1 / 2 ^ 64) ∧ M.passHonest = 1 ∧ P.pass = 1 := by
  have h0 := ok_flat hT (ρ := blocks (1 / 2 ^ 50) (1 / 2 ^ 50)) width65_pos data hm hc
  have h1 := close_flat hT (ρ := blocks (1 / 2 ^ 50) (1 / 2 ^ 50)) width65_pos (fun r => by
    have t0 : (0 : ℝ) < T := by exact_mod_cast hT
    have t1 : (T : ℝ) ≤ 17 := by exact_mod_cast hT'
    rw [one_div_mul_eq_div, div_div_eq_mul_div, div_le_iff₀ (pow_pos (width65_pos r) 2)]
    unfold blocks width65; split_ifs <;> linarith) data fun d => ⟨c d, hc d⟩
  have h2 := keyFree_always h0 (fun _ _ => rfl) h1
  have h3 := equal_flat hT (ρ := blocks (1 / 2 ^ 50) (1 / 2 ^ 50)) data fun d => ⟨c d, hc d⟩
  exact ⟨always _, silent _, rfl, rfl, ok_always h0, ok_silent h0, rfl, fun d => ⟨challengeOk_negacyclic (hc d), rfl⟩,
    fun _ => rfl, narrow_of_equal h3, fixedSplit_of_equal (fun d => challengeOk_negacyclic (hc d)) h3, h2,
    checked_of_free h0 h2, keyFree_silent h0 (fun _ _ => rfl) h1, pass_always h0 fun _ _ => rfl,
    pass_silent h0 fun _ _ => rfl⟩

/-- Control: a test and a plain protocol meet every premise of the counts but the key-free proof, and always pass. -/
theorem control_shown (T : ℕ) (hT : 0 < T) (D : Type) [MeasurableSpace D] (data : Measure D)
    [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ) (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) :
    ∃ (M : Test T D (Vec 11 256) (Vec 11 256)) (P : Plain T D (Vec 11 256) (Vec 11 256) Unit Unit),
      P.toParties = M.toParties ∧ M.data = data ∧ M.Ok ∧ P.Ok ∧ Mldsa65 M.toParties (fun d => negacyclic (c d)) ∧
      Narrow M.toParties ∧ FixedSplit M.toParties (fun d => negacyclic (c d)) ∧ M.passHonest = 1 ∧ P.pass = 1 := by
  have h0 := ok_flat hT (ρ := blocks 6.3 1.41) width65_pos data hm hc
  have h3 := equal_flat hT (ρ := blocks 6.3 1.41) data fun d => ⟨c d, hc d⟩
  exact ⟨always _, silent _, rfl, rfl, ok_always h0, ok_silent h0, mldsa65_gauss hc (fun _ => rfl) fun _ => rfl,
    narrow_of_equal h3, fixedSplit_of_equal (fun d => challengeOk_negacyclic (hc d)) h3, pass_always h0 fun _ _ => rfl,
    pass_silent h0 fun _ _ => rfl⟩

end LowerBounds.Reject.AnyLaw.Covariance
