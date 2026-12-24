import Resets.Witness.Copy
/-! # A repeated draw is a move of the guarded game

The party of `Witness/Copy` is started twice on one string, with no copy. Both processes get the coins of one transcript,
so two answers show the secret. The budget counts such a party as not good. -/
noncomputable section
namespace Resets.Toy
open Classical Finset Function Common Common.Threshold

def repeater : Adversary S (Holding τ × ZMod 3) := fun _ => do
  prepare
  let _ ← order (.start 1 head)
  let _ ← order (.offer 1 fun _ => (0, .inl (.other ())))
  let _ ← order (.go 1)
  let a ← answer 0 0
  let b ← answer 1 1
  pure (hold, b - a)
theorem repeater_wins : G.adv .closed ∅ (G.recovered fun g _ x => x = (g.state ()).store) repeater = 1 := by
  simp [repeater, Model.recovered, Model.adv, Env.pr_eq_mean, Model.game, Model.play, prepare, answer, order, Env.closed,
    Env.fixed, Prog.serve, Model.answer, Model.static, Log.Corrupt, Log.Started, Log.add, Sessions.Desk.take, Sessions.Takes,
    Scheme.link, Sessions.Echo.serve, onOracles, Prog.via, lawWith, call, sample, bind, Prog.bind, pure, Functor.map]
  exact sure fun _ _ => safe _ _ ⟨Nat.one_pos, rfl⟩ trivial (by simp [Log.Corrupt]) (by simp [Log.Started])
end Resets.Toy
