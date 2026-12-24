import MoulinTables.Proof.Engine.Rules
import MoulinTables.Proof.Engine.Values
import MoulinTables.Proof.Engine.LawTouch
import MoulinTables.Proof.Engine.Normal
import MoulinTables.Proof.Engine.Late
import MoulinTables.Proof.Engine.Join
import MoulinTables.Proof.Engine.SimSmall
import MoulinTables.Proof.Engine.SimEngine
import MoulinTables.Proof.Engine.SimTouch
import MoulinTables.Proof.Engine.SimCollect
import MoulinTables.Proof.Engine.Late.Moves
import MoulinTables.Proof.Engine.Runs.ToRuns
import MoulinTables.Proof.Engine.Runs.Joined
import MoulinCores.Proof.Hash.Ruled
import SeedEngine.Main

/-! # Frazil on the engine: the steps joined -/
namespace MoulinTables.Run
open Common SeedEngine SeedEngine.Setting Frame
open MoulinCores.Run.Swap (pr_same)

theorem over_draws [Draws] {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {X : F.Rules C C'} (N : ℕ)
    (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) {k ε} (J : Joined X k ε) : onRunsBy N X P ≤ Pr (gameBy C C'.1 N fun w => translate X (P w)) :=
  over_by normal stepLate (stepSim_of simSmall (simTouch lawTouch) (simEngine valuesShown) (simCollect valuesOut) simLate) N P J
theorem messagesToRuns : ToRuns := fun p F C C' X N P k h h' h'' m b ε J hP => by
  have := @to_by exactDraws programGood (fun _ F _ _ => setting_ok F) SeedEngine.realizes p F C C' X N (fun _ => P) k h h' h'' m b ε J fun _ => hP
  exact (pr_same _ (play_exact N _ P)).symm.trans_le (this.trans_eq (congrArg (· + _) (pr_same _ (play_exact N _ _))))
theorem runsToBatches : OverRuns := fun p F C C' X N P k ε J => by
  have := @over_draws exactDraws p F C C' X N (fun _ => P) k ε J
  exact (pr_same _ (play_exact N _ P)).symm.trans_le (this.trans_eq (MoulinCores.Hash.pr_same (game_exact C C'.1 N _)))
theorem unforgeableOnEngine (wire : Wire.UnforgeableOnMessages) (numbers : Wire.NumbersOnMessages) : UnforgeableOnEngine :=
  onEngine messagesToRuns runsToBatches joinedCalls wire numbers
theorem joinedOnEngine (wire : Wire.JoinedNumbers) : JoinedOnEngine := fun p F C C' X N => by
  refine ⟨fun P => pr_same _ (play_unread N _ P), fun d P k h h' h'' m b ε a J fit dev cap hP => ?_⟩
  have a₁ := @to_by (drawsBy (drawn 17 d)) programGood (fun _ F _ _ => setting_ok F) SeedEngine.realizes p F C C' X N P k h h' h'' m b ε J hP
  have a₂ := @over_draws (drawsBy (drawn 17 d)) p F C C' X N (fun w => through X (P w)) k ε J
  have a₃ := wire p F.R d C C'.1 N (fun w => translate X (through X (P w))) h h' _ ε a J.profile J.rings fit dev J.sets.2 C'.2 cap
    fun w => joinedCalls p F C C' X _ (P w) h h' h'' m b (hP w)
  rw [play_with] at a₁
  rw [game_with] at a₂
  exact ⟨a₃.1, (a₁.trans (add_le_add (a₂.trans a₃.2) le_rfl)).trans_eq (add_comm _ _)⟩

end MoulinTables.Run
