import Moulin.Proof.Majority.Alg.Field
import MoulinHelped.Proof.LinkPlaceBase
import MoulinHelped.Witness.Controls.GameDraw
import MoulinHelped.Witness.Controls.GameFlow
import MoulinHelped.Witness.Controls.RunFitShift
open Shared.Gauss Moulin MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem vals4_one : MoulinMajority.Check.coords 1 0 = 1 := by
  have e : ofCoords (Pi.single 0 1) = 1 := by
    rw [elem4_eq, Finset.sum_eq_single 0 (fun c _ hc => by rw [Pi.single_eq_of_ne hc, zero_smul]) (by simp)]
    simp
  rw [← e, show MoulinMajority.Check.coords (ofCoords (Pi.single 0 1)) = Pi.single 0 1 from MoulinMajority.Check.coords.apply_symm_apply _, Pi.single_eq_same]

theorem bad_first (T : Table G3) (h : BadT T) : plainT T 16 = 1 := by
  obtain ⟨e, he, hv⟩ := h
  rw [P0_k2, Finset.mem_Icc] at he
  obtain rfl : e = 1 := by omega
  have h1 := congrArg MoulinMajority.Check.coords hv
  rw [Nat.cast_one, LinearEquiv.apply_symm_apply] at h1
  simpa [P0, vals4_one] using congrFun h1 0

theorem fit_avg_swap {β γ : Type} (p : PMF β) (q : PMF γ) (F : β → γ → ℝ≥0∞) :
    avg p (fun b => avg q (F b)) = avg q fun c => avg p fun b => F b c := by
  unfold avg
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun _ => tsum_congr fun _ => mul_left_comm ..

theorem avg_add (g : Table G3 → ℝ≥0∞) (d : Table G3) :
    avg (unif (Table G3)) (fun T => g (T + d)) = avg (unif (Table G3)) g := by
  rw [← Tool.Hyb.avg_map (unif (Table G3)) (· + d) g]
  exact congrArg (avg · g) (Linking.Place.unif_equiv (Equiv.addRight d))

theorem first_hit : avg (unif (Table G3)) (fun T => if plainT T 16 = 1 then (1 : ℝ≥0∞) else 0) =
    (Fintype.card Fp : ℝ≥0∞)⁻¹ := by
  obtain ⟨d, hd⟩ := plain_shift
  have hu (u : Fp) : avg (unif (Table G3)) (fun T => if plainT T 16 = 1 then (1 : ℝ≥0∞) else 0) =
      avg (unif (Table G3)) (fun T => if plainT T 16 + u = 1 then (1 : ℝ≥0∞) else 0) := by
    rw [← avg_add _ (d u)]; simp only [hd]
  calc _ = avg (unif Fp) (fun u => avg (unif (Table G3)) (fun T => if plainT T 16 + u = 1 then (1 : ℝ≥0∞) else 0)) :=
        (Tool.Hyb.avg_const _ _).symm.trans (congrArg _ (funext hu))
    _ = avg (unif (Table G3)) (fun T => avg (unif Fp) (fun u => if plainT T 16 + u = 1 then (1 : ℝ≥0∞) else 0)) :=
        fit_avg_swap _ _ _
    _ = avg (unif (Table G3)) (fun _ => (Fintype.card Fp : ℝ≥0∞)⁻¹) := congrArg _ (funext fun T => by
        have h (b : Fp) : (plainT T 16 + b = 1) ↔ (1 * b + plainT T 16 = 1) := by
          constructor <;> intro h <;> linear_combination h
        simp only [h]; exact guess_once 1 _ 1 one_ne_zero)
    _ = _ := Tool.Hyb.avg_const _ _

theorem badRare3' : BadRare3 := by
  refine (Tool.Hyb.avg_mono _ fun T => ?_).trans (first_hit.le.trans ?_)
  · by_cases h : BadT T
    · rw [if_pos h, if_pos (bad_first T h)]
    · rw [if_neg h]; exact bot_le
  · have hc : (2 : ℝ≥0∞) ≤ Fintype.card Fp := by
      rw [ZMod.card]; exact_mod_cast (by norm_num [Moulin.P] : 2 ≤ Moulin.P)
    exact ENNReal.inv_le_inv.2 hc
end MoulinHelped.Ablation.Game.Fit
