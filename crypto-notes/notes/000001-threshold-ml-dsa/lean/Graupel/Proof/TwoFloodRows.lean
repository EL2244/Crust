import Graupel.Proof.FloodRows
import Graupel.Proof.TwoFloodHopSpec
import Graupel.Proof.TwoFloodLock
namespace Graupel.Proof.Two.Flood
export Graupel.Proof.Flood (edge eps_pos fold_le join_pos le_two two_le place_div ratio row samp_le squares two_edge two_sum wide_edge wide_sum)
export Graupel (lockPlaces)
end Graupel.Proof.Two.Flood
noncomputable section
namespace Graupel.Proof.Two.Flood
open Classical Finset Real
variable {s th b : ℝ}

theorem moved : ((2 : ℝ) ^ (-55.14 : ℝ)) ^ 2 ≤ 1.6472 / 2 ^ 111 ∧ ((2 : ℝ) ^ (-43.63 : ℝ)) ^ 2 ≤ 1.670176 / 2 ^ 88 ∧
    ((2 : ℝ) ^ (30.91 : ℝ)) ^ 2 ≤ 1.7655 * 2 ^ 61 := by
  simp only [← rpow_two, ← rpow_mul zero_le_two]
  exact ⟨(two_le (-111) 18 25 1.6472 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num),
    (two_le (-88) 37 50 1.670176 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num),
    (two_le 61 41 50 1.7655 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)⟩
theorem lnR_le {T P : ℕ} (H : ℕ) (hP : lockPlaces T = P) : lnR T H ≤ (1 + 1 / 4096) *
    (2 ^ 60 * (1 / 2 ^ 88 + P * (2.95894 / 2 ^ 80) + T * (4097 + P) * (1.51572 / 2 ^ 93)) + H * (1.2 / 2 ^ 68)) := by
  obtain ⟨m1, -, -, m4, -⟩ := squares
  obtain ⟨m2, m3, m5⟩ := moved
  have p0 : (0 : ℝ) ≤ P := P.cast_nonneg
  have s1 := wide_sum (s := 1314) (by norm_num)
  have s3 := wide_sum (s := 2 ^ 74) (by norm_num)
  have e1 := wide_edge (s := 1314) (by norm_num)
  have e3 := wide_edge (s := 2 ^ 74) (by norm_num)
  have k0 := mul_le_mul_of_nonneg_left m3 p0
  have k1 := mul_le_mul_of_nonneg_left (wide_sum (s := 4.25) le_rfl) p0
  have k2 := mul_le_mul_of_nonneg_left (wide_edge (s := 4.25) le_rfl) p0
  have k3 := mul_le_mul_of_nonneg_left fold_le p0
  have k4 := mul_le_mul_of_nonneg_left samp_le (show 0 ≤ T * (4097 + P : ℝ) by positivity)
  have h : (Flood.Step.cost T .reshare) ≤ (1 + 1 / 4096) * (1.2 / 2 ^ 68) := by
    simp only [Step.cost, Step.shifts, SmudgeStep.sums, SmudgeStep.edges, SmudgeStep.folds, SmudgeStep.samps, SmudgeStep.cap, SmudgeStep.dev, SmudgeStep.size,
      SmudgeStep.parties, reduceCtorEq, if_false, Nat.cast_ofNat]
    linarith [samp_le]
  have := mul_le_mul_of_nonneg_left h (H.cast_nonneg (α := ℝ))
  unfold lnR row
  generalize (Flood.Step.cost T .reshare) = c at this ⊢
  simp only [Step.cost, Step.shifts, SmudgeStep.sums, SmudgeStep.edges, SmudgeStep.folds, SmudgeStep.samps, SmudgeStep.cap, SmudgeStep.dev, SmudgeStep.size,
    SmudgeStep.parties, hP, place_div, reduceCtorEq, if_true, if_false, Nat.cast_ofNat, Nat.cast_one]
  linarith [two_sum, two_edge]
theorem totals : Totals :=
  have a := le_two (x := -7.9) (-8) 1 10 1.07 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := le_two (x := -4.4) (-5) 3 5 1.515 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  ⟨(lnR_le (P := 1462) _ rfl).trans (le_trans (by norm_num) a),
  (lnR_le (P := 2150) _ rfl).trans (le_trans (by norm_num) (le_two (-8) 7 10 1.6 (by norm_num) (by norm_num) (by norm_num) (by norm_num))),
  (lnR_le (P := 16384) _ rfl).trans (le_trans (by norm_num) b), (lnR_le (P := 1462) _ rfl).trans (le_trans (by norm_num) a),
  (lnR_le (P := 16384) _ rfl).trans (le_trans (by norm_num) b)⟩
end Graupel.Proof.Two.Flood
