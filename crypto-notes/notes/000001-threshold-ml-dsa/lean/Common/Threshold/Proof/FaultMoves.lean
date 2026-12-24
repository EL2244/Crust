import Common.Threshold.Statement.FaultMoves
import Common.Threshold.Proof.Moves
/-! # Proofs: each written play under a fault is run through the definitions -/
set_option linter.unusedSimpArgs false
noncomputable section
namespace Common.Threshold.Moves
open Classical Finset Function Common

theorem draws : Draws := fun κ => ⟨tally_tossed κ, fun h => h.1 0 0 (.inr ()) 0 [], fun h => h.2 (fun _ => False) none () []⟩
theorem history : History := fun κ => pr_sure _ _ (by
  simp [kept, Scheme.keeping, call, Model.game, Model.play, Leaves, Reading.watch,
    Reading.reply, plain, start, send, Prog.serve, Prog.bind, Model.answer, Scheme.link, bind, pure, Functor.map, sample, Log.Corrupt,
    started_nil, started_step, started_corrupt, some_other, forall_and, Log.add, Model.static, Model.adaptive, Model.roaming, update_apply])
theorem restores : Restores := by
  refine ⟨?_, fun keep => ?_⟩
  · simp [restored, Scheme.restoring, Scheme.lift, Prog.via, call, Scheme.withStore, Store.serve, Nat.pair_eq_pair, Gets, Reading.chance, Model.adv, Model.game, Model.play, Env.Pr, Env.closed, Env.law_fixed, fixed, Reading.watch,
    Reading.reply, plain, start, send, Prog.serve, Prog.bind, Model.answer, Scheme.link, bind, pure, Functor.map, sample, Log.Corrupt,
    started_nil, started_step, started_corrupt, some_other, forall_and, Log.add, Model.static, Model.adaptive, Model.roaming, update_apply]
  · cases keep <;>
    simp [restored, Scheme.restoring, Scheme.lift, Prog.via, call, Scheme.withStore, Store.serve, Nat.pair_eq_pair, Gets, Reading.chance, Model.adv, Model.game, Model.play, Env.Pr, Env.closed, Env.law_fixed, fixed, Reading.watch,
    Reading.reply, plain, start, send, Prog.serve, Prog.bind, Model.answer, Scheme.link, bind, pure, Functor.map, sample, Log.Corrupt,
    started_nil, started_step, started_corrupt, some_other, forall_and, Log.add, Model.static, Model.adaptive, Model.roaming, update_apply]
theorem repeats : Repeats := by
  refine ⟨fun κ => pr_sure _ _ ?_, ?_⟩
  · simp [repeated, Scheme.repeating, Scheme.lift, Prog.via, call, Scheme.withStore, Store.serve, Model.game, Model.play, Leaves, Reading.watch,
    Reading.reply, plain, start, send, Prog.serve, Prog.bind, Model.answer, Scheme.link, bind, pure, Functor.map, sample, Log.Corrupt,
    started_nil, started_step, started_corrupt, some_other, forall_and, Log.add, Model.static, Model.adaptive, Model.roaming, update_apply]
  · simp [repeated, Scheme.repeating, Scheme.lift, Prog.via, call, Scheme.withStore, Store.serve, Gets, Reading.chance, Model.adv, Model.game, Model.play, Env.Pr, Env.closed, Env.law_fixed, fixed, Reading.watch,
    Reading.reply, plain, start, send, Prog.serve, Prog.bind, Model.answer, Scheme.link, bind, pure, Functor.map, sample, Log.Corrupt,
    started_nil, started_step, started_corrupt, some_other, forall_and, Log.add, Model.static, Model.adaptive, Model.roaming, update_apply]
theorem supplies : Supplies := by
  simp [Supplies, supplied, Scheme.supplied, Gets, Reading.chance, Model.adv, Model.game, Model.play, Env.Pr, Env.closed, Env.law_fixed, fixed, Reading.watch,
    Reading.reply, plain, start, send, Prog.serve, Prog.bind, Model.answer, Scheme.link, bind, pure, Functor.map, sample, Log.Corrupt,
    started_nil, started_step, started_corrupt, some_other, forall_and, Log.add, Model.static, Model.adaptive, Model.roaming, update_apply]
theorem leaks : Leaks := by
  simp [Leaks, leaked, Scheme.leaking, Gets, Reading.chance, Model.adv, Model.game, Model.play, Env.Pr, Env.closed, Env.law_fixed, fixed, Reading.watch,
    Reading.reply, plain, start, send, Prog.serve, Prog.bind, Model.answer, Scheme.link, bind, pure, Functor.map, sample, Log.Corrupt,
    started_nil, started_step, started_corrupt, some_other, forall_and, Log.add, Model.static, Model.adaptive, Model.roaming, update_apply]
end Common.Threshold.Moves
