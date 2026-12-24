import LowerBounds.Reject.AnyLaw.Shares.Witness.Counts
/-! # Replicated pieces

Each signer's part is a piece of its own plus an even share of one common piece. At two signers these are the parts of
replicated sharing for 2 of 3. In the protocol of the proof a signer reads its part alone. The parts are correlated and longer than
what a coalition lacks, and still the lacked directions are orthogonal. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Shares.Witness
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State negacyclic width65 Hard)
open LowerBounds.Reject.AnyLaw.Covariance (ChallengeOk blocks width65_pos challengeOk_negacyclic)
open scoped ENNReal NNReal InnerProductSpace

variable {T : ℕ}

/-- Signer `j`'s own piece. -/
def own (j : Fin T) : Space (T + 1) := unit j.castSucc

/-- Signer `j`'s part: its own piece and an even share of the common one. -/
def split (j : Fin T) : Space (T + 1) := own j + (1 / T : ℝ) • unit (Fin.last T)

theorem inner_own (i j : Fin T) : ⟪own i, own j⟫_ℝ = if i = j then 1 else 0 := by
  simp [own, inner_unit]

theorem last_own (j : Fin T) : ⟪unit (Fin.last T), own j⟫_ℝ = 0 := unit_ne _ _ (Fin.castSucc_lt_last j).ne'

theorem inner_split (i j : Fin T) : ⟪split i, own j⟫_ℝ = if i = j then 1 else 0 := by
  rw [split, inner_add_left, real_inner_smul_left, last_own, inner_own, mul_zero, add_zero]

theorem norm_split (j : Fin T) : ‖split j‖ ^ 2 = 1 + (1 / T : ℝ) ^ 2 := by
  rw [split, norm_add_sq_real, real_inner_smul_right, real_inner_comm, last_own, norm_smul, own, norm_unit, norm_unit,
    Real.norm_eq_abs, mul_one, sq_abs]
  ring

/-- **Witness on replicated pieces.** For up to 17 signers and any distribution of ML-DSA-65 challenges, a plain protocol
on these parts meets every premise of the counts and passes with a positive chance. The least eigenvalue is 1, and each
part is longer than the key along the lacked direction. -/
theorem witness_replicated (T : ℕ) (hT : 0 < T) (hT' : T ≤ 17) (D : Type) [MeasurableSpace D] (data : Measure D)
    [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ) (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) :
    ∃ P : Protocol T 11 256 (T + 1) D ℝ Bool, P.data = data ∧ (∀ d, P.chal d = negacyclic (c d)) ∧ P.part = split ∧
      P.lack = own ∧ P.Ok ∧ (∀ d, ChallengeOk 49 (P.chal d)) ∧ P.spread = blocks 6.3 1.41 ∧
      (∀ j, 0 < P.reach j ∧ Hard (P.reach j * 1.41) (P.reach j * 6.3)) ∧ Narrow P ∧ P.Gap 1 ∧ P.Gap (1 / 10 ^ 5) ∧
      P.KeyFree (1 / 2 ^ 64) ∧ 0 < P.pass ∧ ∀ j, P.reach j ^ 2 < ‖P.part j‖ ^ 2 := by
  have t0 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have t1 : (T : ℝ) ≤ 17 := by exact_mod_cast hT'
  have hn : ∀ j : Fin T, ‖split j‖ ^ 2 ≤ 2 := fun j => by
    have : (1 / T : ℝ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one (by linarith)).2 t0)
    rw [norm_split]; linarith
  have hμ := moment_setting (data := data) (ϱ := fun j r => ‖split (T := T) j‖ * blocks 6.3 1.41 r) hT width65_pos hc
    (a := 2 / 10 ^ 7) (y := 0.999) (X := 1.01) (fun j r => short hT hT' (width65_pos r) (by
      have := hn j
      rw [mul_pow]; unfold blocks width65; split_ifs <;> nlinarith) (sq_nonneg _)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hg : (1 / 2 : ℝ) * (1 / 2 ^ 70) ≤ 1 / 2 ^ 70 - (T : ℕ) * ((1 / 2 ^ 70) ^ (1 + 1) * 1.01 ^ 11) := by
    have := mul_le_mul_of_nonneg_right t1 (show (0 : ℝ) ≤ (1 / 2 ^ 70) ^ (1 + 1) * 1.01 ^ 11 by positivity)
    refine le_trans ?_ (sub_le_sub_left this _)
    norm_num
  obtain ⟨h1, h2, h3⟩ := cut_shared (ρ := blocks 6.3 1.41) (k := split) (ω := own) (g := 1 / 2 ^ 70) (ε := 1 / 2 ^ 64)
    (ok_setting hm) (pieces_setting hT width65_pos) hT (fun j r => rfl) (fun j => norm_unit _)
    (fun i j h => (inner_split i j).trans (if_neg h)) (by positivity) one_pos (by norm_num) (by positivity) hμ
    (Gauss.error_le one_pos (by positivity) (le_trans (by norm_num) (mul_le_mul_of_nonneg_left hg (by norm_num))))
  have gap : ∀ c : Fin T → ℝ, ‖∑ j, c j • own j‖ ^ 2 = ∑ j, c j ^ 2 := fun c => by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, inner_sum]
    simp only [real_inner_smul_right, inner_own, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true, sq]
  refine ⟨_, rfl, fun _ => rfl, rfl, rfl, h1, fun d => challengeOk_negacyclic (hc d), rfl,
    fun j => hard_one ((inner_split j j).trans (if_pos rfl)), narrow_setting hT, fun c => ?_, fun c => ?_, h2,
    lt_of_lt_of_le (ENNReal.ofReal_pos.2 (mul_pos (by positivity) (lt_of_lt_of_le (by norm_num) hg))) h3, fun j => ?_⟩
  · exact (one_mul _).le.trans (gap c).ge
  · refine le_trans ?_ (gap c).ge
    have : 0 ≤ ∑ j, c j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith
  · change ⟪split j, own j⟫_ℝ ^ 2 < ‖split j‖ ^ 2
    have : (0 : ℝ) < (1 / T : ℝ) ^ 2 := by positivity
    rw [inner_split, if_pos rfl, norm_split]; linarith

end LowerBounds.Reject.AnyLaw.Shares.Witness
