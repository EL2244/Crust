import Resets.Proof.Containment
/-! # A control for containment

Machine `false` keeps its coin, and machine `true` shows its coin. If a fault at the second may take the coins of
the first, which is outside the set of hit machines, the adversary always learns the kept coin. The reduction learns it
half of the time. So the set must hold each machine whose coins are taken. -/
noncomputable section
namespace Resets.Clone
open Classical Function Common Common.Threshold

abbrev τ : Types := { Id := Bool, Card := Bool, Pub := Unit, Key := Unit, Msg := Unit, Sig := Unit }
abbrev S : Scheme τ Empty fun _ => Unit where
  In := Unit
  Out := Bool
  State := Bool
  Coins := Bool
  setup := pure ((), fun _ => false, ())
  card _ i := i
  coins := unif Bool
  step i _ _ c s := pure (if i then ((c, []), s) else ((false, []), c))
  ideal _ _ x := x.elim
  verify _ _ _ _ := pure False
theorem tossed : S.Tossed := ⟨fun _ _ _ _ _ => trivial, fun _ _ x => x.elim⟩
/-- The fault of repeated coins, with no rule on their source. -/
def loose : Fault S (S.repeating tossed) := { Fault.repeating S tossed with source := fun _ => none }
def reader : Adversary (S.repeating tossed) Bool := fun _ => do
  let _ ← call (R := Move.Reply) (Move.step (S := S.repeating tossed) false 0 (.inr (.inl ())))
  let _ ← call (R := Move.Reply) (Move.step (S := S.repeating tossed) true 0 (.inr (.inr (false, 0))))
  match ← call (R := Move.Reply) (Move.step (S := S.repeating tossed) true 0 (.inr (.inl ()))) with
  | some (some b, _) => pure b
  | _ => pure false
theorem source_needed : ¬ loose.Contained := fun h => by
  have := h Bool (fun _ => 0) .closed ∅ {true} (fun a _ s => pure (a = s ⟨false, by simp⟩)) reader
  simp [Model.adv, Env.pr_eq_mean, Model.game, Model.play, reader, loose, Fault.repeating, Fault.model, Fault.Lets,
    Fault.reduction, Fault.host, Fault.moves, Scheme.repeating, Scheme.lift, Scheme.withStore, Store.serve, Env.closed,
    Env.fixed, Prog.serve, Model.answer, Model.static, Log.Corrupt, Log.add, Scheme.link, Prog.via, lawWith, call, sample,
    bind, Prog.bind, pure, Functor.map, mean_unif, ind] at this
  rw [ENNReal.inv_two_add_inv_two] at this
  norm_num at this
end Resets.Clone
