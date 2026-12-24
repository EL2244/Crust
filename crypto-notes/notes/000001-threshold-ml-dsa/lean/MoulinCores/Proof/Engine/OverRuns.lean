import MoulinCores.Proof.Engine.Normal
import MoulinCores.Proof.Engine.First.Star
import MoulinCores.Proof.Engine.First.TauRight
import MoulinCores.Proof.Engine.LateLeft
import MoulinCores.Proof.Engine.LateRight
import MoulinCores.Proof.Engine.Outputs
import MoulinCores.Proof.Engine.LawKits
import MoulinCores.Proof.Engine.LawCores
import MoulinCores.Proof.Engine.SimSmall
import MoulinCores.Proof.Engine.SimStart
import MoulinCores.Proof.Engine.SimEnter
import MoulinCores.Proof.Engine.SimEngine
import MoulinCores.Proof.Engine.SimCollect
import MoulinCores.Proof.Engine.SimLate

import MoulinCores.Proof.Engine.Runs.ToRuns
import MoulinCores.Proof.Joined.Second

/-! # The functionality on the three programs gives the ideal batches -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly SeedEngine SeedEngine.Setting Frame Swap Normal

/-- Exact noise, beside the game on messages. -/
@[reducible] def exactDraws : Draws where
  law p a := p.noise a 0
  tau _ := 0
  move := Wire.move
  hash _ _ _ _ _ _ := rfl
  other _ _ _ _ _ _ _ _ _ := rfl
  enter C C' N key n i j E a b s := by
    obtain ⟨W, V, y⟩ := s
    rw [Joined.Second.move_enter, Wire.moveWith, Joined.entry_same (g := Joined.Second.early key) n i j E 0 _ V rfl]
/-- A sampler, beside the game that draws by it. -/
@[reducible] def drawsBy (ν : Vec 5 Short → PMF Pair) : Draws where
  law _ := ν
  tau _ := 0
  move := Wire.moveWith ν
  hash _ _ _ _ _ _ := rfl
  other C C' N key x a b s h := by
    rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try rfl
    cases x <;> first | rfl | exact h.elim
  enter _ _ _ _ _ _ _ _ _ _ _ := rfl

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {X : F.Rules C C'}
theorem over_draws [Draws] (good : ProgramsGood) {k} (J : Joined X k) (N : Counts) {W : Type} (μ : PMF (Key × W))
    (P : W → F.RunPlayer C C' (Bytes × Sig)) : (func X.profile X.matching).Pr (playOn (Draws.law p) N μ (F.runPorts C C') P) ≤
      Pr (gameBy (C := C) (C' := C') N μ fun w => translate N X (P w)) :=
  have g := good p F C C' X J.profile J.frame J.rules J.setting.within
  over_by N X starLeft (@stepLeft ·) (fun _ => stepSim_of simFirst simHash simSmall (simStart valuesOut lawNonces lawKits)
    (simEnter lawCores valuesTerms valuesOut)
    (simEngine valuesShown valuesTerms) (simCollect valuesShown valuesOut) (simLate valuesShown valuesOut)) (@stepRight ·) tauPlain
    ⟨J.profile, J.frame, J.setting, J.rules, g.1, g.2⟩ μ P

theorem overRuns (good : ProgramsGood) : OverRuns := fun p F C C' X N P k J => by
  rw [onRuns, pr_same _ (play_same N P)]
  refine (@over_draws p F C C' X exactDraws good k J N _ _ fun _ => P).trans_eq (Hash.pr_same ?_)
  rw [Joined.Second.game_eq]
  refine .trans (.sample_bind _ _ _) (.right _ fun key => .trans (.sample_map _ _ _) (.trans (.sample_pure _ _) (.of_eq ?_)))
  congr! 3
  funext x s; rcases x with x | x <;> rfl
/-- The same step with a sampler and the opened values. -/
theorem overShown (good : ProgramsGood) {k} (J : Joined X k) (N : Counts) (ν) (P : Opened → F.RunPlayer C C' (Bytes × Sig)) :
    (func X.profile X.matching).Pr (playOn ν N ((ideal Stock.key).bind fun key => (opened key.2.1).map (key, ·)) (F.runPorts C C') P) ≤
      Pr (Wire.gameShown ν C C'.1 N fun w => translate N X (P w)) := by
  refine (@over_draws p F C C' X (drawsBy ν) good k J N _ _ P).trans_eq (Hash.pr_same ?_)
  rw [Joined.Second.shown_eq]
  refine .trans (.sample_bind _ _ _) (.right _ fun key => .trans (.sample_map _ _ _) (.right _ fun w => .of_eq ?_))
  congr! 3
  funext x s; rcases x with x | x <;> rfl

end MoulinCores.Run
