import LowerBounds.Reject.AnyLaw.Covariance.Witness.Always
import LowerBounds.Reject.AnyLaw.Covariance.Witness.Spread
/-! # The premises of the counts can be met

At ML-DSA-65's numbers, with equal Gaussian pieces and key parts at the hard pair `(1.41, 6.3)`, the local cut spoken in
turn, the local cut on free inputs and the joint cut on checked inputs meet every premise of the three counts. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Covariance
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Gauss (Vec State negacyclic width65 equal65 local65 joint65 Hard)
open scoped ENNReal NNReal

theorem equal_gauss {T : ℕ} {E : Type} {M : Gauss.Model T 11 256 E} (h : M.PiecesOk) (hw : M.width = width65)
    (hs : ∀ j r, M.share j r = 1 / T) (j : Fin T) : Equal T (M.pieceDist j) :=
  equal_pi _ (fun _ => memLp_id_gaussianReal' _ (by simp)) fun i => by
    rw [variance_id_gaussianReal, M.coe_pieceVar j h, hw, hs]; exact le_of_eq (by ring)

theorem mldsa65_gauss {T : ℕ} {D E : Type} [MeasurableSpace D] {M : Gauss.Model T 11 256 E} {data : Measure D} {e : D → E}
    {c : D → Fin 256 → ℤ} (hc : ∀ d, IsChallenge (c d)) (hM : ∀ d, M.chal (e d) = negacyclic (c d))
    (hs : ∀ j, M.spread j = blocks 6.3 1.41) : Mldsa65 (gaussParties M data e) fun d => negacyclic (c d) :=
  ⟨rfl, fun d => ⟨challengeOk_negacyclic (hc d), by beta_reduce; rw [← hM d]; rfl⟩, fun j =>
    ⟨6.3, 1.41, by norm_num, by norm_num, Gauss.hard_vertex, by rw [← hs j]; rfl⟩⟩

theorem plain_of_turns {T : ℕ} {D : Type} [MeasurableSpace D] {data : Measure D} {c : D → Fin 256 → ℤ}
    (hc : ∀ d, IsChallenge (c d)) {g : ℝ} {N : ℝ≥0∞}
    (h : (Talk.turns65 T data c g).Ok ∧ Talk.Mldsa65 (Talk.turns65 T data c g).toSetting ∧
      (Talk.turns65 T data c g).KeyFree (1 / 2 ^ 64) ∧ N ≤ (Talk.turns65 T data c g).pass) :
    ∃ P : Plain T D (Vec 11 256) (Vec 11 256) ℝ Bool, P.data = data ∧ P.Ok ∧
      Mldsa65 P.toParties (fun d => negacyclic (c d)) ∧ Narrow P.toParties ∧ P.KeyFree (1 / 2 ^ 64) ∧ N ≤ P.pass :=
  have hp := h.2.1.1
  ⟨ofTalk (Talk.turns65 T data c g), rfl, ok_ofTalk h.1 hp, mldsa65_gauss hc (fun _ => rfl) fun _ => rfl,
    narrow_of_equal fun j d => (pieceDist_gauss hp j d).symm ▸ equal_gauss hp rfl (fun _ _ => rfl) j,
    keyFree_ofTalk hp h.2.2.1, (pass_ofTalk hp).symm ▸ h.2.2.2⟩

/-- For any distribution of ML-DSA-65 challenges, a plain protocol meets every premise of the counts 61, 1,280 and 44,000,
and passes at least once in 250, 15,200 and 1,950,000 attempts. -/
theorem witness_plain (T N : ℕ) (hT : (T, N) ∈ [(9, 250), (13, 15200), (17, 1950000)]) (D : Type) [MeasurableSpace D]
    (data : Measure D) [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ) (hm : Measurable c)
    (hc : ∀ d, IsChallenge (c d)) :
    ∃ P : Plain T D (Vec 11 256) (Vec 11 256) ℝ Bool, P.data = data ∧ P.Ok ∧
      Mldsa65 P.toParties (fun d => negacyclic (c d)) ∧ Narrow P.toParties ∧ P.KeyFree (1 / 2 ^ 64) ∧ 1 / N ≤ P.pass := by
  obtain ⟨h1, h2, h3⟩ := Talk.witness_turns data c hm hc
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hT
  rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [plain_of_turns hc h1, plain_of_turns hc h2, plain_of_turns hc h3]

theorem test_of_equal {T : ℕ} {D : Type} [MeasurableSpace D] [Countable D] [MeasurableSingletonClass D] {data : PMF D}
    {c : D → Fin 256 → ℤ} (hc : ∀ d, IsChallenge (c d)) {acc : D → (Fin T → State 11 256) → ℝ}
    (h : Gauss.Mldsa65 (equal65 T data c 6.3 1.41 acc)) :
    let M := ofGauss (equal65 T data c 6.3 1.41 acc)
    M.Ok ∧ Mldsa65 M.toParties (fun d => negacyclic (c d)) ∧ Narrow M.toParties ∧
      FixedSplit M.toParties fun d => negacyclic (c d) :=
  have he : ∀ j d, Equal T ((ofGauss (equal65 T data c 6.3 1.41 acc)).pieceDist j d) := fun j d =>
    (pieceDist_gauss h.2.1 j d).symm ▸ equal_gauss h.2.1 rfl (fun _ _ => rfl) j
  ⟨ok_ofGauss h.1 h.2.1, mldsa65_gauss hc (fun _ => rfl) fun _ => rfl, narrow_of_equal he,
    fixedSplit_of_equal (fun d => challengeOk_negacyclic (hc d)) he⟩

/-- For any distribution of ML-DSA-65 challenges on countable data, a test on free inputs meets every premise of the
counts 61, 1,280 and 44,000, and passes at least once in 250, 15,200 and 1,950,000 attempts. -/
theorem witness_free (T N : ℕ) (hT : (T, N) ∈ [(9, 250), (13, 15200), (17, 1950000)]) (D : Type) [MeasurableSpace D]
    [Countable D] [MeasurableSingletonClass D] (data : PMF D) (c : D → Fin 256 → ℤ) (hc : ∀ d, IsChallenge (c d)) :
    ∃ M : Test T D (Vec 11 256) (Vec 11 256), M.data = data.toMeasure ∧ M.Ok ∧
      Mldsa65 M.toParties (fun d => negacyclic (c d)) ∧ Narrow M.toParties ∧
      FixedSplit M.toParties (fun d => negacyclic (c d)) ∧ M.KeyFree (1 / 2 ^ 64) ∧ 1 / N ≤ M.passHonest := by
  have key : ∀ {T : ℕ} {g : ℝ} {N : ℝ≥0∞}, (Gauss.Mldsa65 (local65 T data c g) ∧ (local65 T data c g).KeyFree (1 / 2 ^ 64) ∧
      N ≤ (local65 T data c g).passHonest) → ∃ M : Test T D (Vec 11 256) (Vec 11 256), M.data = data.toMeasure ∧ M.Ok ∧
      Mldsa65 M.toParties (fun d => negacyclic (c d)) ∧ Narrow M.toParties ∧
      FixedSplit M.toParties (fun d => negacyclic (c d)) ∧ M.KeyFree (1 / 2 ^ 64) ∧ N ≤ M.passHonest := fun h =>
    have h0 := test_of_equal hc h.1
    ⟨_, rfl, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, keyFree_ofGauss h.1.1 h.1.2.1 h.2.1,
      h.2.2.trans_eq (pass_ofGauss h.1.2.1 _).symm⟩
  obtain ⟨h1, h2, h3⟩ := Gauss.witness data c hc
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hT
  rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [key h1, key h2, key h3]

/-- A joint test on checked inputs meets every premise of the counts 3.9, 7.5 and 12, and passes at least once in 5, 11
and 22 attempts. This is more often than the counts for free inputs allow, so free inputs are needed there. -/
theorem witness_checked (T N : ℕ) (hT : (T, N) ∈ [(9, 5), (13, 11), (17, 22)]) (D : Type) [MeasurableSpace D]
    [Countable D] [MeasurableSingletonClass D] (data : PMF D) (c : D → Fin 256 → ℤ) (hc : ∀ d, IsChallenge (c d)) :
    ∃ M : Test T D (Vec 11 256) (Vec 11 256), M.data = data.toMeasure ∧ M.Ok ∧
      Mldsa65 M.toParties (fun d => negacyclic (c d)) ∧ Narrow M.toParties ∧
      FixedSplit M.toParties (fun d => negacyclic (c d)) ∧ M.KeyFreeChecked (1 / 2 ^ 64) ∧ 1 / N ≤ M.passHonest := by
  have key : ∀ {T : ℕ} {g : ℝ} {N : ℝ≥0∞}, (Gauss.Mldsa65 (joint65 T data c g) ∧
      (joint65 T data c g).KeyFreeChecked (1 / 2 ^ 64) ∧ N ≤ (joint65 T data c g).passHonest) →
      ∃ M : Test T D (Vec 11 256) (Vec 11 256), M.data = data.toMeasure ∧ M.Ok ∧
      Mldsa65 M.toParties (fun d => negacyclic (c d)) ∧ Narrow M.toParties ∧
      FixedSplit M.toParties (fun d => negacyclic (c d)) ∧ M.KeyFreeChecked (1 / 2 ^ 64) ∧ N ≤ M.passHonest := fun h =>
    have h0 := test_of_equal hc h.1
    ⟨_, rfl, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, keyFreeChecked_ofGauss h.1.1 h.1.2.1 h.2.1,
      h.2.2.trans_eq (pass_ofGauss h.1.2.1 _).symm⟩
  obtain ⟨h1, h2, h3⟩ := Gauss.control_checked data c hc
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hT
  rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [key h1, key h2, key h3]

end LowerBounds.Reject.AnyLaw.Covariance
