import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.EarlyDith
import MoulinMajority.Witness.Controls.GamePass
import MoulinMajority.Witness.Controls.RunShowSplitDefs
import MoulinMajority.Witness.PackedControls.GameCoverHub
open MoulinMajority.Ablation
noncomputable section
namespace MoulinMajority.Packed.Ablation.Game.Cover
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Ablation.Game (table_split dith_split fixDith DrewSeat)
open scoped ENNReal

def s3 : Party Gc := ⟨3, by decide⟩
def dithLawC : PMF (ℕ → Pair) := nth <$> each 64 fun _ => dither (Gc.roundingRow 0)
def dithsLawC : PMF (Party Gc → ℕ → Pair) := do
  let d0 ← dithLawC; let d1 ← dithLawC; let d2 ← dithLawC; let d3 ← dithLawC
  pure fun j => if j = s0 then d0 else if j = s1 then d1 else if j = s2 then d2 else d3

theorem narrowC (t : Task Gc) : t.roundingRow = Gc.roundingRow 0 := rfl

theorem fixedC_eq (μ : Mode Gc (Laws Uc)) (T : Table Gc) (δ : Party Gc → ℕ → Pair) :
    fixedC μ T δ = fixDith (fixDith (fixDith (fixDith (μ.fixT 0 T) s0 (δ s0)) s1 (δ s1)) s2 (δ s2)) s3 (δ s3) := rfl

theorem splitsC (A : Prog (Move Gc) Move.Reply (ℕ × Moulin.Fp)) : SplitsC A := by
  refine ⟨dithsLawC, fun stop k => ?_⟩
  let μ := mode' Task.plan Uc stop (·.redraw Task.plan) k
  have hd (w : World Gc) (a : PrepRun Gc) : μ.dither w a = Uc.pick dithLawC := by
    show Uc.pick (nth <$> each 64 fun _ => dither a.transcript.task.roundingRow) = Uc.pick (nth <$> each 64 fun _ => dither (Gc.roundingRow 0))
    rw [narrowC]
  unfold worthAt Game.worthC
  refine (table_split _ _ Task.plan μ (fun _ => rfl) _ _ _).trans (congrArg _ (funext fun T => ?_))
  refine (dith_split _ _ Task.plan (μ.fixT 0 T) s0 dithLawC (fun w a _ => hd w a) _ _ _).trans ?_
  simp only [dithsLawC, early_pmf_bind, early_pmf_pure, Shared.Gauss.Tool.Hyb.avg_bind',
    Game.avg_pmf_pure]
  refine congrArg _ (funext fun v0 => ?_)
  refine (dith_split _ _ Task.plan (fixDith (μ.fixT 0 T) s0 v0) s1 dithLawC (fun w a ha => by
    show (if a.party = s0 ∧ ¬ DrewSeat s0 w then pure v0 else μ.dither w a) = _
    rw [if_neg (by rw [ha]; exact fun h => absurd h.1 (by decide))]; exact hd w a) _ _ _).trans ?_
  refine congrArg _ (funext fun v1 => ?_)
  refine (dith_split _ _ Task.plan (fixDith (fixDith (μ.fixT 0 T) s0 v0) s1 v1) s2 dithLawC (fun w a ha => by
    show (if a.party = s1 ∧ ¬ DrewSeat s1 w then pure v1 else
      (if a.party = s0 ∧ ¬ DrewSeat s0 w then pure v0 else μ.dither w a)) = _
    rw [if_neg (by rw [ha]; exact fun h => absurd h.1 (by decide)), if_neg (by rw [ha]; exact fun h => absurd h.1 (by decide))]
    exact hd w a) _ _ _).trans ?_
  refine congrArg _ (funext fun v2 => ?_)
  refine (dith_split _ _ Task.plan (fixDith (fixDith (fixDith (μ.fixT 0 T) s0 v0) s1 v1) s2 v2) s3 dithLawC (fun w a ha => by
    show (if a.party = s2 ∧ ¬ DrewSeat s2 w then pure v2 else (if a.party = s1 ∧ ¬ DrewSeat s1 w then pure v1 else
      (if a.party = s0 ∧ ¬ DrewSeat s0 w then pure v0 else μ.dither w a))) = _
    rw [if_neg (by rw [ha]; exact fun h => absurd h.1 (by decide)), if_neg (by rw [ha]; exact fun h => absurd h.1 (by decide)),
      if_neg (by rw [ha]; exact fun h => absurd h.1 (by decide))]
    exact hd w a) _ _ _).trans ?_
  refine congrArg _ (funext fun v3 => ?_)
  rw [fixedC_eq]
  rfl
end MoulinMajority.Packed.Ablation.Game.Cover
