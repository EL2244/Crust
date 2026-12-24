import RimeCapped.Levers.Witness.Offset
import RimeCapped.Levers.Witness.Rows
import Common.Tools.RingRot
/-! # Centre gives 0 at 0, so the specified offset is a turn of v₀ there -/
noncomputable section
namespace RimeCapped.Levers.Wit.File
open Classical Finset Function Common RimeCapped.Wit

theorem sweep_zero (F : Bytes) (j : ℕ) : sweep F 0 j = 0 := by
  simp only [sweep, Pi.zero_apply, mul_zero, sum_const_zero, add_zero, zero_add]
  rw [show sgn 16 (0 - 16 * (sgn 32 4096 / 2 ^ 13)) = 0 by decide +kernel]
  exact update_eq_self j 0
theorem sweeps_zero (F : Bytes) (l : List ℕ) : l.foldl (sweep F) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.foldl_cons, sweep_zero, ih]
theorem centre_zero (F : Bytes) (p) : centre F 0 p = 0 := by
  have f : (phase 0 + 128) / 2 ^ 8 % 16 = 0 := by simp [phase, q]
  have g : (fun j => (∑ p : Fin 256, dual F j p * ((phase ((0 : Fin 256 → Fq) p) + 128) / 2 ^ 8 % 16) + 8) % 16 - 8) = (0 : ℕ → ℤ) := by
    funext j; simp only [Pi.zero_apply, f, mul_zero, sum_const_zero]; norm_num
  unfold centre
  rw [g]
  simp only [sweeps_zero, Pi.zero_apply, zero_mul, sum_const_zero]
  decide +kernel
theorem offShort : OffShort := fun L0 F h e => by
  refine lt_of_le_of_lt (size_le_iff_abs.2 fun i => ?_) (show 2 ^ 17 < _ by norm_num)
  have w (x : Vec 5 ℤ) : (fun p : Fin 256 => ((523776 / L0 * ((0 : Fin 256 → ZMod L0) p).val : ℕ) : Fq) +
      ((0 : Mat).app (modq x) - scaleUp (high 0)) (finProdFinEquiv (0, p))) = 0 := by
    funext p; simp [app_zero_mat, Levers.Wit.high_zero]
  simp only [off, w, centre_zero, zero_add]
  split_ifs
  · rw [Negacyclic.rot_apply]
    split_ifs
    · rw [abs_neg]; exact size_le_iff_abs.1 h _
    · exact size_le_iff_abs.1 h _
  all_goals norm_num
theorem offSigns_of (h : RowsSign) : OffSigns := fun r hr rate F v => h r hr _ rate F (offShort _ F v)
end RimeCapped.Levers.Wit.File
