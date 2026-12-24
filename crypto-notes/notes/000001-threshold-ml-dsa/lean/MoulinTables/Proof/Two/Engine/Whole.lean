import MoulinTables.Proof.Two.Engine.Rules
import MoulinTables.Proof.Two.Engine.Values
import MoulinTables.Proof.Two.Engine.LawTouch
import MoulinTables.Proof.Two.Engine.Normal
import MoulinTables.Proof.Two.Engine.Late
import MoulinTables.Proof.Two.Engine.Join
import MoulinTables.Proof.Two.Engine.SimSmall
import MoulinTables.Proof.Two.Engine.SimEngine
import MoulinTables.Proof.Two.Engine.SimTouch
import MoulinTables.Proof.Two.Engine.SimCollect
import MoulinTables.Proof.Two.Engine.Late.Moves
import MoulinTables.Proof.Two.Engine.Runs.Joined
import MoulinCores.Proof.Hash.Ruled
import SeedEngine.Main

/-! # Frazil on the engine in two rounds: the steps joined -/
namespace MoulinTables.Two.Run
open Common SeedEngine SeedEngine.Setting _root_.MoulinTables.Two.Run.Frame
open MoulinCores.Run.Swap (pr_same)

/-- The setting is in bounds. -/
def Settled : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f), 1 ≤ p.f → C ⊆ C'.1 → (F.setting C C').Ok
/-- The step from the functionality to ideal batches, for each way to draw the noise and each value that is shown first. -/
def OverDraws : Prop := ∀ [Draws] (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : ℕ)
  (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) (k : ℕ) (ε : ℝ), Joined X k ε → onRunsBy N X P ≤ Pr (gameBy C C'.1 N fun w => translate X (P w))

theorem toRuns_of (good : ProgramGood) (sets : Settled) : ToRuns := fun p F C C' X N P k h h' h'' m b ε J hP => by
  have := @to_by exactDraws good sets SeedEngine.realizes p F C C' X N (fun _ => P) k h h' h'' m b ε J fun _ => hP
  exact (pr_same _ (play_exact N _ P)).symm.trans_le (this.trans_eq (congrArg (· + _) (pr_same _ (play_exact N _ _))))
theorem overRuns_of (step : OverDraws) : OverRuns := fun p F C C' X N P k ε J => by
  have := @step exactDraws p F C C' X N (fun _ => P) k ε J
  exact (pr_same _ (play_exact N _ P)).symm.trans_le (this.trans_eq (MoulinCores.Hash.pr_same (game_exact C C'.1 N _)))
theorem unforgeableOnEngine_of (good : ProgramGood) (sets : Settled) (step : OverDraws) (wire : Wire.UnforgeableOnMessages)
    (numbers : Wire.NumbersOnMessages) : UnforgeableOnEngine :=
  onEngine (toRuns_of good sets) (overRuns_of step) joinedCalls wire numbers
theorem joinedOnEngine_of (good : ProgramGood) (sets : Settled) (step : OverDraws) (wire : Wire.JoinedNumbers) : JoinedOnEngine := fun p F C C' X N => by
  refine ⟨fun P => pr_same _ (play_unread N _ P), fun d P k h h' h'' m b ε a J fit dev cap hP => ?_⟩
  have a₁ := @to_by (drawsBy (drawn p.row.n d)) good sets SeedEngine.realizes p F C C' X N P k h h' h'' m b ε J hP
  have a₂ := @step (drawsBy (drawn p.row.n d)) p F C C' X N (fun w => through X (P w)) k ε J
  have a₃ := wire p F.R d C C'.1 N (fun w => translate X (through X (P w))) h h' _ ε a J.profile J.rings fit dev J.sets.2 C'.2 cap
    fun w => joinedCalls p F C C' X _ (P w) h h' h'' m b (hP w)
  rw [play_with] at a₁
  rw [game_with] at a₂
  exact ⟨a₃.1, (a₁.trans (add_le_add (a₂.trans a₃.2) le_rfl)).trans_eq (add_comm _ _)⟩

theorem settled : Settled := fun _ F _ _ => setting_ok F
theorem overDraws : OverDraws := fun _ _ _ _ _ N P _ _ J =>
  over_by normal stepLate (stepSim_of simSmall (simTouch lawTouch) (simEngine valuesShown) (simCollect valuesOut) simLate) N P J
theorem messagesToRuns : ToRuns := toRuns_of programGood settled
theorem runsToBatches : OverRuns := overRuns_of overDraws
theorem unforgeableOnEngine (wire : Wire.UnforgeableOnMessages) (numbers : Wire.NumbersOnMessages) : UnforgeableOnEngine :=
  unforgeableOnEngine_of programGood settled overDraws wire numbers
theorem joinedOnEngine (wire : Wire.JoinedNumbers) : JoinedOnEngine := joinedOnEngine_of programGood settled overDraws wire

end MoulinTables.Two.Run
