import Common.Threshold.Statement.Rounds.Records
import Common.Threshold.Proof.SessionsTools
/-! # Proof that a held request stays open -/
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
noncomputable section
namespace Common.Threshold.Rounds.Records
open Classical Finset Function Common Witness Sessions
abbrev go : Input parrot := (0, .inl (.other none))
abbrev task : Task toy := .prepare (held 0) {1}
/-- Beside the cheaters that hold the request, a session makes no move, and the first one leaves the request open. -/
theorem session_holds (l u) : ∃ v u' rs, (waiting.lead () 0 task ()).serve (waiting.host (holding false) () task l) ((), u, []) =
    .ret ((v, ()), (), u', rs) ∧ (l = [] → u' 1 = some (go, none)) := by
  refine ⟨_, _, _, by simp only [waiting, Prog.serve, Coordinator.host, holding, Bool.false_eq_true, false_and, if_false]; rfl, ?_⟩
  rintro rfl
  simp [Coordinator.Fits, terms, Task.parties, Task.old, Task.new, Task.Covers, Option.filter]
theorem carried_later : ∃ f : Option (Unit × List (Note toy)) → List (Record parrot),
    waiting.life (holding false) () 2 () () (fun _ => none) [] = .ask (.step 1 0 go.2) fun y => .ret (f y) := by
  obtain ⟨v, u, rs, e, h⟩ := session_holds [] fun _ => none
  choose v' u' rs' e' _ using session_holds [⟨task, rs, v⟩]
  obtain ⟨n, g⟩ : ∃ n : _ → Mail parrot, waiting.guard 0 () rs.flatten (.step 1 0 go.2) u = .ask (.step 1 0 go.2) fun y => .ret (y, n y) :=
    ⟨_, by rw [Coordinator.guard, if_pos ⟨rfl, h rfl⟩]; rfl⟩
  refine ⟨fun y => [⟨task, rs' (n y), v' (n y)⟩, ⟨task, rs, v⟩], ?_⟩
  show Prog.bind (Prog.serve _ (waiting.lead () 0 task ()) _) _ = _
  rw [e]
  show Prog.bind (Prog.bind (waiting.guard 0 () (rs.flatten ++ []) _ u) _) _ = _
  rw [List.append_nil, g]
  refine congrArg (Prog.ask _) (funext fun y => ?_)
  show Prog.bind (Prog.serve _ (waiting.lead () 0 task ()) _) _ = _
  rw [e']; rfl
theorem stays_open : StaysOpen := by
  refine ⟨fun t => by simp [waiting, Prog.Calls, Act.isRound], pr_one _ _ ?_, pr_zero _ _ ?_, pr_one _ _ ?_⟩
  rotate_left 2
  · obtain ⟨f, e⟩ := carried_later
    show Leaves id (Prog.bind (Prog.serve plain.answer (waiting.life (holding false) () 2 () () (fun _ => none) []) _) _)
    rw [e]
    simp [Prog.serve, bind_eq, Prog.bind, sample, Model.answer, Model.adaptive, Model.static, Leaves, Log.add, Log.Corrupt, Log.Started]
  all_goals simp [Model.game, Model.play, Coordinator.beside, Coordinator.life, Coordinator.host, Coordinator.guard, waiting, holding, carry,
    Prog.serve, bind_eq, Law.map_eq, Prog.bind, call, sample, Model.answer, Model.adaptive, Model.static, Leaves, Log.add, Option.filter,
    Coordinator.Fits, terms, Task.parties, Task.old, Task.new, Task.Covers, Record.frames, Log.Corrupt, Log.Started]
end Common.Threshold.Rounds.Records
