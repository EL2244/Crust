import LowerBounds.Reject.AnyLaw.Shares.Witness.Counts
/-! # A sharing whose parts depend on each other

Two of the signers hold correlated parts, and the directions that their coalitions lack meet at a product of 4/5. The
local cut against whole parts, at a small level, meets every premise of the counts. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Shares.Witness
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State negacyclic width65 Hard)
open LowerBounds.Reject.AnyLaw.Covariance (ChallengeOk blocks width65_pos challengeOk_negacyclic)
open scoped ENNReal NNReal InnerProductSpace

variable {m : ℕ}

/-- The parts: `(5/3) e₀`, `e₁ - (4/3) e₀`, and unit vectors for the other signers. -/
def tied (j : Fin (m + 2)) : Space (m + 2) :=
  if j = 0 then (5 / 3 : ℝ) • unit 0 else if j = 1 then unit 1 - (4 / 3 : ℝ) • unit 0 else unit j

/-- The directions that the coalitions lack: `(3/5) e₀ + (4/5) e₁`, and unit vectors for the other signers. -/
def tilted (j : Fin (m + 2)) : Space (m + 2) := if j = 0 then (3 / 5 : ℝ) • unit 0 + (4 / 5 : ℝ) • unit 1 else unit j

theorem inner_tied (i j : Fin (m + 2)) : ⟪tied i, tilted j⟫_ℝ = if i = j then 1 else 0 := by
  have h01 : (0 : Fin (m + 2)) ≠ 1 := Fin.zero_ne_one
  unfold tied tilted
  by_cases hi : i = 0 <;> by_cases hi' : i = 1 <;> by_cases hj : j = 0 <;>
    simp_all [inner_add_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right, inner_unit, norm_unit, eq_comm]

theorem norm_tilted (j : Fin (m + 2)) : ‖tilted j‖ = 1 := by
  have h01 : (0 : Fin (m + 2)) ≠ 1 := Fin.zero_ne_one
  unfold tilted
  split_ifs
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      unit_ne _ _ h01, norm_smul, norm_smul, norm_unit, norm_unit]
    norm_num
  · exact norm_unit j

theorem norm_tied (j : Fin (m + 2)) : ‖tied j‖ ^ 2 ≤ 25 / 9 := by
  have h01 : (1 : Fin (m + 2)) ≠ 0 := Fin.zero_ne_one.symm
  unfold tied
  split_ifs
  · rw [norm_smul, norm_unit]; norm_num
  · rw [norm_sub_sq_real, real_inner_smul_right, unit_ne _ _ h01, norm_smul, norm_unit, norm_unit]; norm_num
  · rw [norm_unit]; norm_num

theorem tied_inner : ⟪tied (m := m) 0, tied 1⟫_ℝ = -(20 / 9) := by
  have h01 : (0 : Fin (m + 2)) ≠ 1 := Fin.zero_ne_one
  simp only [tied, if_true, if_neg h01.symm, inner_sub_right, real_inner_smul_left, real_inner_smul_right, inner_unit,
    if_neg h01]
  norm_num

theorem tilted_inner : ⟪tilted (m := m) 0, tilted 1⟫_ℝ = 4 / 5 := by
  have h01 : (0 : Fin (m + 2)) ≠ 1 := Fin.zero_ne_one
  simp only [tilted, if_true, if_neg h01.symm, inner_add_left, real_inner_smul_left, inner_unit, if_neg h01]
  norm_num

theorem not_gap {R n : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω]
    {P : Protocol (m + 2) R n (m + 2) D Ω Msg} (h : P.lack = tilted) : ¬P.Gap (1 / 4) := fun hg => by
  have := hg (Fin.cons 1 (Fin.cons (-1) 0))
  simp only [h, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, zero_smul, sum_const_zero, add_zero,
    one_smul, neg_smul, Fin.succ_zero_eq_one, ← sub_eq_add_neg] at this
  rw [norm_sub_sq_real, tilted_inner, norm_tilted, norm_tilted] at this
  norm_num at this

/-- **Witness on dependent parts.** For 2 to 17 signers and any distribution of ML-DSA-65 challenges, a plain protocol on
two correlated parts meets every premise of the counts and passes with a positive chance. The least eigenvalue of its
Gram matrix lies between `10^-5` and 1/4. -/
theorem witness_dependent (m : ℕ) (hm' : m + 2 ≤ 17) (D : Type) [MeasurableSpace D] (data : Measure D)
    [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ) (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) :
    ∃ P : Protocol (m + 2) 11 256 (m + 2) D ℝ Bool, P.data = data ∧ (∀ d, P.chal d = negacyclic (c d)) ∧ P.Ok ∧
      (∀ d, ChallengeOk 49 (P.chal d)) ∧ P.spread = blocks 6.3 1.41 ∧
      (∀ j, 0 < P.reach j ∧ Hard (P.reach j * 1.41) (P.reach j * 6.3)) ∧ Narrow P ∧ P.Gap (1 / 10 ^ 5) ∧
      P.KeyFree (1 / 2 ^ 64) ∧ 0 < P.pass ∧ ⟪P.part 0, P.part 1⟫_ℝ ≠ 0 ∧ ¬P.Gap (1 / 4) := by
  have hT : 0 < m + 2 := by omega
  have t1 : ((m + 2 : ℕ) : ℝ) ≤ 17 := by exact_mod_cast hm'
  have hμ := moment_setting (data := data) (ϱ := fun j r => ‖tied (m := m) j‖ * blocks 6.3 1.41 r) hT width65_pos hc
    (a := 2 / 10 ^ 7) (y := 0.999) (X := 1.01) (fun j r => short hT hm' (width65_pos r) (by
      have := norm_tied j
      rw [mul_pow]; unfold blocks width65; split_ifs <;> nlinarith) (sq_nonneg _)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hg : (1 / 2 : ℝ) * (1 / 2 ^ 70) ≤ 1 / 2 ^ 70 - (m + 2 : ℕ) * ((1 / 2 ^ 70) ^ (1 + 1) * 1.01 ^ 11) := by
    have := mul_le_mul_of_nonneg_right t1 (show (0 : ℝ) ≤ (1 / 2 ^ 70) ^ (1 + 1) * 1.01 ^ 11 by positivity)
    refine le_trans ?_ (sub_le_sub_left this _)
    norm_num
  obtain ⟨h1, h2, h3⟩ := cut_shared (ρ := blocks 6.3 1.41) (k := tied) (ω := tilted) (g := 1 / 2 ^ 70) (ε := 1 / 2 ^ 64)
    (ok_setting hm) (pieces_setting hT width65_pos) hT (fun j r => rfl) norm_tilted
    (fun i j h => (inner_tied i j).trans (if_neg h)) (by positivity) one_pos (by norm_num) (by positivity) hμ
    (Gauss.error_le one_pos (by positivity) (le_trans (by norm_num) (mul_le_mul_of_nonneg_left hg (by norm_num))))
  refine ⟨_, rfl, fun _ => rfl, h1, fun d => challengeOk_negacyclic (hc d), rfl,
    fun j => hard_one ((inner_tied j j).trans (if_pos rfl)), narrow_setting hT,
    gap_of_dual (k := tied) inner_tied (by norm_num) ?_, h2, lt_of_lt_of_le (ENNReal.ofReal_pos.2 (mul_pos (by positivity)
      (lt_of_lt_of_le (by norm_num) hg))) h3, tied_inner.trans_ne (by norm_num), not_gap rfl⟩
  have := sum_le_sum (s := univ) fun (j : Fin (m + 2)) _ => norm_tied j
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

end LowerBounds.Reject.AnyLaw.Shares.Witness
