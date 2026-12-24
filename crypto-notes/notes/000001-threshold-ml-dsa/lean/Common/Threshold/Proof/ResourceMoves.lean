import Common.Threshold.Statement.ResourceMoves
import Common.Threshold.Proof.Moves
/-! # Proofs: each written play over a resource is run through the definitions -/
set_option linter.unusedSimpArgs false
noncomputable section
namespace Common.Threshold.Moves
open Classical Finset Function Common

theorem channels : Channels := fun hide => by
  cases hide <;>
  simp [Answers, Resource.channels, Gets, Reading.chance, Model.adv, Model.game, Model.play, Env.Pr, Env.closed, Env.law_fixed, fixed, Reading.watch,
    Reading.reply, plain, start, send, Prog.serve, Prog.bind, Model.answer, Scheme.link, bind, pure, Functor.map, sample, Log.Corrupt,
    started_nil, started_step, started_corrupt, some_other, forall_and, Log.add, Model.static, Model.adaptive, Model.roaming, update_apply]
theorem ledger : Ledger := by
  simp [Ledger, Answers, Resource.log, Gets, Reading.chance, Model.adv, Model.game, Model.play, Env.Pr, Env.closed, Env.law_fixed, fixed, Reading.watch,
    Reading.reply, plain, start, send, Prog.serve, Prog.bind, Model.answer, Scheme.link, bind, pure, Functor.map, sample, Log.Corrupt,
    started_nil, started_step, started_corrupt, some_other, forall_and, Log.add, Model.static, Model.adaptive, Model.roaming, update_apply]
theorem computation : Computation := fun named => by
  cases named <;> constructor <;>
  simp [Answers, Resource.compute, Gets, Reading.chance, Model.adv, Model.game, Model.play, Env.Pr, Env.closed, Env.law_fixed, fixed, Reading.watch,
    Reading.reply, plain, start, send, Prog.serve, Prog.bind, Model.answer, Scheme.link, bind, pure, Functor.map, sample, Log.Corrupt,
    started_nil, started_step, started_corrupt, some_other, forall_and, Log.add, Model.static, Model.adaptive, Model.roaming, update_apply]
end Common.Threshold.Moves
