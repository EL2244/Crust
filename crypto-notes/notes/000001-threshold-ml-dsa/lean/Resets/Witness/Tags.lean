import Resets.Witness.Copy
import Resets.Statement.Keyed
/-! # A witness for the keyed form

The honest network of `Witness/Copy` carries the party's tag back to it, and the first round runs within the budget. -/
noncomputable section
namespace Resets.Toy
open Classical Finset Function Common Common.Threshold

abbrev S' := P.keyed U Bool Bool
def X : P.Round := fun _ => (0, .inl (.other ()))
def move (x : Command τ ⊕ P.Order' U Bool) := call (R := Move.Reply) (Move.step (S := S') () 0 x)
def carrier : Adversary S' Unit := fun _ => do
  let _ ← move (.inl (.other ()))
  let _ ← move (.inr (.inl (.start 0 0)))
  let _ ← move (.inr (.inl (.offer 0 X)))
  let a ← move (.inr (.inr ((), (0, [X]), none)))
  let _ ← move (.inr (.inr ((), (0, [X]), (a.bind fun r => r.1.getRight?).or (some false))))
  let _ ← move (.inr (.inl (.go 0)))
theorem carrier_limited : Limited carrier 0 1 := fun _ => by
  refine ⟨by simp [carrier, move, call, bind, Prog.bind, Prog.Calls, pure], ?_⟩
  simp only [carrier, move, call, bind, Prog.bind, Prog.Calls, pure]
  refine ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ =>
    ⟨Bool.toNat_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩⟩⟩⟩
theorem keyed_runs : keyedAdv ∅ (.static fun _ => 0 : Model S') .closed (withinTags fun _ g => pure (g.log.events.length = 6 ∧
    (∀ r x n, .step () r x (.inl .refused) n ∉ g.log.events) ∧
    ∃ x y, g.log.events.head? = some (.step () 0 x (.inl (.ran head y)) []))) carrier = 1 := by
  simp [keyedAdv, aside, keeps, carrier, move, X, withinTags, untagged, Env.pr_eq_mean, Model.game, Model.play, Env.closed, Env.fixed,
    Prog.serve, Model.answer, Model.static, Log.Corrupt, Log.Started, Log.add, Sessions.Desk.take, Sessions.Takes,
    Sessions.Core.act, Sessions.first, Sessions.val, holds, Scheme.link, onOracles, Prog.via, lawWith, call, sample, bind,
    Prog.bind, pure, Functor.map]
  refine (congrArg ENNReal.toReal (ind_pos fun H i r x y n a => ?_)).trans rfl
  rw [filter_eq_empty_iff.2 fun j _ => not_not.2 ⟨by simp [Log.Corrupt], by simp +contextual⟩]; simp
end Resets.Toy
