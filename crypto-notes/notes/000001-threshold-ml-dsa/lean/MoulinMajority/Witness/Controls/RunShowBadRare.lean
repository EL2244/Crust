import MoulinMajority.Witness.Controls.RunShowBadPlace
import MoulinMajority.Witness.Controls.RunShowWalkSplit
open Shared.Gauss Moulin MoulinMajority.Check
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem bad_num : ((Task.plan t3).signs : ℝ≥0∞) * (Fintype.card Fp : ℝ≥0∞)⁻¹ + ENNReal.ofReal (3183 / (Moulin.P : ℝ) ^ 8) ≤
    2⁻¹ := by
  have hs : (Task.plan t3).signs ≤ 2 ^ 21 := (fits3 t3 t3_ok rfl).counts.1
  have hP : (0 : ℝ) < (Moulin.P : ℝ) := by norm_num [Moulin.P]
  have e1 : (Fintype.card Fp : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((Moulin.P : ℝ)⁻¹) := by
    rw [ZMod.card, ENNReal.ofReal_inv_of_pos hP, ENNReal.ofReal_natCast]
  have e2 : ((Task.plan t3).signs : ℝ≥0∞) = ENNReal.ofReal ((Task.plan t3).signs : ℝ) := (ENNReal.ofReal_natCast _).symm
  rw [e1, e2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hs' : ((Task.plan t3).signs : ℝ) ≤ 2 ^ 21 := by exact_mod_cast hs
  have hr : ((Task.plan t3).signs : ℝ) * (Moulin.P : ℝ)⁻¹ + 3183 / (Moulin.P : ℝ) ^ 8 ≤ 2⁻¹ := by
    calc ((Task.plan t3).signs : ℝ) * (Moulin.P : ℝ)⁻¹ + 3183 / (Moulin.P : ℝ) ^ 8 ≤ 2 ^ 21 * (Moulin.P : ℝ)⁻¹ + 3183 / (Moulin.P : ℝ) ^ 8 := by
          gcongr
      _ ≤ 2⁻¹ := by norm_num [Moulin.P]
  calc ENNReal.ofReal (((Task.plan t3).signs : ℝ) * (Moulin.P : ℝ)⁻¹ + 3183 / (Moulin.P : ℝ) ^ 8) ≤ ENNReal.ofReal 2⁻¹ :=
        ENNReal.ofReal_le_ofReal hr
    _ = 2⁻¹ := by rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp

theorem badRare' : BadRare := by
  have hlt : ∀ n ∈ range (Task.plan t3).signs, n < ((Task.plan t3).count t3 false).1 := fun n hn => by
    have := mem_range.1 hn; have := bad_hc; omega
  have hpt (T : Table G3) : (if BadAt T then (1 : ℝ≥0∞) else 0) ≤
      (∑ n ∈ range (Task.plan t3).signs, if badTot T false n = 0 then (1 : ℝ≥0∞) else 0) +
      (if ∃ e ∈ Icc 1 (Task.plan t3).k2, ofCoords (fun c : Fin 8 =>
        badTot T false ((Task.plan t3).signs + (Task.plan t3).masks + 16 + c)) = (e : Kp) then (1 : ℝ≥0∞) else 0) := by
    by_cases h : BadAt T
    · rw [if_pos h]
      rcases h with ⟨n, hn, h0⟩ | hcoin
      · refine le_trans ?_ le_self_add
        refine le_trans ?_ (Finset.single_le_sum (f := fun n => if badTot T false n = 0 then (1 : ℝ≥0∞) else 0)
          (fun _ _ => zero_le) (mem_range.2 hn))
        simp only [badTot, h0, if_true, le_refl]
      · refine le_trans ?_ le_add_self
        rw [if_pos hcoin]
    · rw [if_neg h]; exact zero_le
  calc avg (unif (Table G3)) (fun T => if BadAt T then (1 : ℝ≥0∞) else 0)
      ≤ avg (unif (Table G3)) (fun T => (∑ n ∈ range (Task.plan t3).signs, if badTot T false n = 0 then (1 : ℝ≥0∞) else 0) +
        (if ∃ e ∈ Icc 1 (Task.plan t3).k2, ofCoords (fun c : Fin 8 =>
          badTot T false ((Task.plan t3).signs + (Task.plan t3).masks + 16 + c)) = (e : Kp) then (1 : ℝ≥0∞) else 0)) :=
        Tool.Hyb.avg_mono _ hpt
    _ = (∑ n ∈ range (Task.plan t3).signs, avg (unif (Table G3)) (fun T => if badTot T false n = 0 then (1 : ℝ≥0∞) else 0)) +
        avg (unif (Table G3)) (fun T => if ∃ e ∈ Icc 1 (Task.plan t3).k2, ofCoords (fun c : Fin 8 =>
          badTot T false ((Task.plan t3).signs + (Task.plan t3).masks + 16 + c)) = (e : Kp) then (1 : ℝ≥0∞) else 0) := by
        rw [Tool.Hyb.avg_add, Find.avg_finset_sum]
    _ ≤ ((Task.plan t3).signs : ℝ≥0∞) * (Fintype.card Fp : ℝ≥0∞)⁻¹ + ENNReal.ofReal (3183 / (Moulin.P : ℝ) ^ 8) := by
        refine add_le_add (le_of_eq ?_) bad_coin
        rw [Finset.sum_congr rfl fun n hn => bad_place n (hlt n hn), Finset.sum_const, card_range, nsmul_eq_mul]
    _ ≤ 2⁻¹ := bad_num
end MoulinMajority.Ablation.Game
