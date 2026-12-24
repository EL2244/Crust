import Graupel.Keygen.Joins.Proof.Solvers.Forms
import Graupel.Proof.Resharing.NumThrough
/-! # The calls of signing and resharing as a later game -/
noncomputable section
namespace Graupel.Reshare.Joins
open Classical Function Common Common.Threshold Graupel.Keygen.Joins.Paths
open Graupel.Keygen.Links.Counts (Full full_step)
variable {E : Evaluator} {L : Line} {kem : Kem}

theorem core_full {CT EK : Type} (c : Core E L) (r) (x : Command (types L EK) ⊕ Input ⊕ Msg CT) : Full (c.step r x) := by
  unfold Core.step greet advance Role.tags Role.heard whenever digestOf Reshare.keys
  dsimp only
  repeat' first
    | with_reducible first
      | exact .pure _ | exact .call _ | exact .unif | refine .ite ?_ ?_ | refine .bind ?_ fun _ => ?_ | refine .map ?_
      | refine .each fun _ => ?_ | refine .elim ?_ fun _ => ?_
    | (refine .via (full_step ..) fun y => ?_; cases y <;> exact .call _)
    | split
theorem step_all (F : Prims E L kem.CT) (i r x c s) : All ((scheme F).step i r x c s) 8960 := by
  refine raised (Prog.Calls.map (served (core_full ..) ((rated_core (d := 1) (b := 0) (e := 0) ..).mono (by simp)) (fun y _ => ?_) _))
  cases y; exacts [(one _).map, trivial, trivial]
theorem _root_.Graupel.Keygen.Joins.movingLight : Graupel.Keygen.Joins.MovingLight := fun c E L kem F C Λ => by
  suffices h : (∀ α win (out : α → α), (moving F C Λ c win out).Moves 8960) ∧ (moving F C Λ c plainGoal id).Ends 4 from
    ⟨fun α win out => over_moves (fun _ => one _) (drawn_moves (h.1 α win out)), over_ends (fun _ => one _) (drawn_ends h.2), h⟩
  refine ⟨fun α win out => ?_, fun _ _ => .map ?_⟩
  · rintro (⟨m, r, x⟩ | z | _) b
    exacts [.ite (step_calls _ Empty.elim (step_all F m r x) _).map trivial, (one _).map, trivial]
  · exact (valid_calls _ (fun _ _ _ _ => checked (fun _ => one _) ..) ..).bind_le (b := 0) (fun _ => trivial) le_rfl
end Graupel.Reshare.Joins
