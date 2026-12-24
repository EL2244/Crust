import MoulinHelped.Proof.Findings.DrawsCoin
import MoulinHelped.Proof.Findings.FamilyShift
import MoulinHelped.Witness.Controls.RunShowBadShift
open Shared.Gauss Moulin MoulinMajority MoulinMajority.Check MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

abbrev badTot (T : Table G3) : Dealt := Find.totals t3 (ownOf t3 T 0)

theorem bad_place (n : ℕ) (hn : n < ((Task.plan t3).count t3 false).1) :
    avg (unif (Table G3)) (fun T => if badTot T false n = 0 then (1 : ℝ≥0∞) else 0) = (Fintype.card Fp : ℝ≥0∞)⁻¹ := by
  obtain ⟨shift, hs⟩ := bad_totals_shift
  rw [Find.avg_unif_shifts _ (fun x : Fp => shift (Pi.single n ((x, 0) : Twin)))]
  have hc (x : Fp) : (cut ((Task.plan t3).count t3 false) (Pi.single n ((x, 0) : Twin)) n).1 = x := by
    simp only [cut, if_pos hn, Pi.single_eq_same]
  have inner (T : Table G3) : (∑ x : Fp, if badTot (T + shift (Pi.single n ((x, 0) : Twin))) false n = 0
      then (1 : ℝ≥0∞) else 0) = 1 := by
    simp only [badTot, hs, hc]
    have h (x : Fp) : (Find.totals t3 (ownOf t3 T 0) false n + x = 0) ↔
        (x = -Find.totals t3 (ownOf t3 T 0) false n) := by
      constructor <;> intro h <;> linear_combination h
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine (congrArg _ (funext fun T => ?_)).trans (Tool.Hyb.avg_const _ _)
  beta_reduce
  rw [inner T, one_div]

theorem bad_hc : (Task.plan t3).signs + (Task.plan t3).masks + 24 ≤ ((Task.plan t3).count t3 false).1 := by
  show _ ≤ ((Task.plan t3).signs + (Task.plan t3).masks + 32 + 16 * (Task.plan t3).k1 + 16 * (Task.plan t3).k2, 16).1
  omega

theorem bad_coin : avg (unif (Table G3)) (fun T => if ∃ e ∈ Icc 1 (Task.plan t3).k2, ofCoords (fun c : Fin 8 =>
      badTot T false ((Task.plan t3).signs + (Task.plan t3).masks + 16 + c)) = (e : Kp) then (1 : ℝ≥0∞) else 0) ≤
    ENNReal.ofReal (3183 / (Moulin.P : ℝ) ^ 8) := by
  obtain ⟨shift, hs⟩ := bad_totals_shift
  have hk2 : (Task.plan t3).k2 ≤ 3183 := by have := (fits3 t3 t3_ok rfl).sized.2.2.2; omega
  rw [Find.avg_unif_shifts _ (fun y : Fin 8 → Fp => shift (Find.coinSpikeV (Task.plan t3) y))]
  refine (Tool.Hyb.avg_mono _ fun T => ?_).trans (Tool.Hyb.avg_const _ _).le
  beta_reduce
  simp only [badTot, hs]
  have hcount := Find.coin_bad_count (Task.plan t3) t3 bad_hc (fun n => Find.totals t3 (ownOf t3 T 0) false n)
  rw [Finset.sum_boole, Find.card_vals4]
  have hP : (0 : ℝ) < (Moulin.P : ℝ) ^ 8 := by positivity
  rw [ENNReal.ofReal_div_of_pos hP, show ((3183 : ℝ)) = ((3183 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast,
    show ((Moulin.P : ℝ) ^ 8) = ((Moulin.P ^ 8 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
  exact ENNReal.div_le_div_right (by exact_mod_cast hcount.trans hk2) _
end MoulinHelped.Ablation.Game
