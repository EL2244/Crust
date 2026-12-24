import MoulinMajority.Proof.EarlyDith
import MoulinMajority.Witness.Controls.GamePass
import MoulinMajority.Witness.Controls.RunShowSplitDefs
import MoulinMajority.Witness.Controls.RunShowWalkHub
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal

def SplitsFirst (mem : Member) (lock : Bool) : Prop := ∀ (stop : Bool) (k : ℕ),
  worthC mem lock Task.plan (mode' Task.plan (U1 G3) stop (·.redraw Task.plan) k) (pay1 G3) A2 s1 =
    avg (unif (Table G3)) fun T => avg dithsLaw3 fun δ =>
      worthC mem lock Task.plan (splitMode (mode' Task.plan (U1 G3) stop (·.redraw Task.plan) k) T δ) (pay1 G3) A2 s1

theorem seat_ne01 : s0 ≠ s1' := by decide
theorem seat_ne02 : s0 ≠ s2 := by decide
theorem seat_ne12 : s1' ≠ s2 := by decide
theorem narrow3 (t : Task G3) : t.roundingRow = G3.roundingRow 0 := rfl

theorem splitsFirst (mem : Member) (lock : Bool) : SplitsFirst mem lock := by
  intro stop k
  have hd (w : World G3) (a : PrepRun G3) :
      (mode' Task.plan (U1 G3) stop (·.redraw Task.plan) k).dither w a = (U1 G3).pick dithLaw3 := by
    show (U1 G3).pick (nth <$> each 64 fun _ => dither a.transcript.task.roundingRow) =
      (U1 G3).pick (nth <$> each 64 fun _ => dither (G3.roundingRow 0))
    rw [narrow3]
  let μ := mode' Task.plan (U1 G3) stop (·.redraw Task.plan) k
  unfold worthC
  refine (table_split mem lock Task.plan μ (fun _ => rfl) _ _ _).trans (congrArg _ (funext fun T => ?_))
  refine (dith_split mem lock Task.plan (μ.fixT 0 T) s0 dithLaw3 (fun w a _ => hd w a) _ _ _).trans ?_
  simp only [dithsLaw3, early_pmf_bind, early_pmf_pure, Shared.Gauss.Tool.Hyb.avg_bind', avg_pmf_pure]
  refine congrArg _ (funext fun v0 => ?_)
  refine (dith_split mem lock Task.plan (fixDith (μ.fixT 0 T) s0 v0) s1' dithLaw3 (fun w a ha => by
    show (if a.party = s0 ∧ ¬ DrewSeat s0 w then pure v0 else μ.dither w a) = _
    rw [if_neg (by rw [ha]; exact fun h => seat_ne01 h.1.symm)]; exact hd w a) _ _ _).trans ?_
  refine congrArg _ (funext fun v1 => ?_)
  refine (dith_split mem lock Task.plan (fixDith (fixDith (μ.fixT 0 T) s0 v0) s1' v1) s2 dithLaw3 (fun w a ha => by
    show (if a.party = s1' ∧ ¬ DrewSeat s1' w then pure v1 else
      (if a.party = s0 ∧ ¬ DrewSeat s0 w then pure v0 else μ.dither w a)) = _
    rw [if_neg (by rw [ha]; exact fun h => seat_ne12 h.1.symm), if_neg (by rw [ha]; exact fun h => seat_ne02 h.1.symm)]
    exact hd w a) _ _ _).trans ?_
  refine congrArg _ (funext fun v2 => ?_)
  rfl
end MoulinMajority.Ablation.Game
