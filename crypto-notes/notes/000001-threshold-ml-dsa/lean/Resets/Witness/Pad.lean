import Resets.Witness.Sealing
import Resets.Statement.Padded
/-! # A witness for the padded form

The party of `Witness/Copy` now issues a token with its nonce, and the premises on the protocol hold for it. Its first
round is fixed by the header and leaves in the clear, with the token. Its second round leaves under a pad. Nothing is
refused, and the budget holds. -/
noncomputable section
namespace Resets.Toy
open Classical Finset Function Common Common.Threshold

abbrev P₃ : Sessions τ Empty fun _ => Unit := { P with
  next := fun _ s m _ x c => .ret <| match x.2, m with
    | .inl _, _ => ((0, [.token ()]), some c)
    | .inr e, some y => ((y + e * s, []), none)
    | .inr _, none => ((0, []), none)
  tossed := fun _ _ _ _ _ _ => trivial
  echo := fun _ _ => some () }
theorem tells : Tells (P := P₃) (U := U) fun _ _ => [] := fun i _ m _ X _ _ => by
  rcases h : (X i).2 with _ | _ <;> cases m <;> simp [h, Leaves]
theorem quorum_le (H : U.Head) : U.quorum H ≤ #(U.signers H) := le_rfl
abbrev S₃ := P₃.padded U Bool (ZMod 2) (fun _ => some first) fun _ _ => []
def tell (x : Command τ ⊕ (P₃.Order U ⊕ Unit × P₃.Node U)) := call (R := Move.Reply) (Move.step (S := S₃) () 0 x)
def reader : Adversary S₃ (ZMod 3) := fun _ => do
  let _ ← tell (.inl (.other ()))
  let _ ← tell (.inr (.inl (.start 0 0)))
  let _ ← tell (.inr (.inl (.offer 0 first)))
  let _ ← tell (.inr (.inl (.go 0)))
  let _ ← tell (.inr (.inl (.offer 0 fun _ => (0, .inr 0))))
  let some (.inl (.ran _ y), _) ← tell (.inr (.inl (.go 0))) | pure 0
  pure (y - (← call (R := Move.Reply) (Move.oracle (S := S₃) (.inr (.inr ((), 0), 0, [fun _ => (0, .inr 0), first])))))
theorem reader_bounded : Bounded reader 0 1 := fun _ => by
  constructor <;> simp only [reader, tell, call, bind, Prog.bind, Prog.Calls, pure] <;>
    refine ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ =>
      ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ?_⟩⟩⟩⟩⟩⟩ <;> split <;> simp [Prog.Calls]
theorem padded_runs : paddedAdv ∅ (Model.static fun _ => 0 : Model S₃) (fun x => x.elim)
    (withinPads fun _ g => pure (g.log.events.length = 6 ∧ (∀ r x n, .step () r x (.inl .refused) n ∉ g.log.events) ∧
      g.log.Noted () 0 (.token ()))) reader = 1 := by
  simp [paddedAdv, aside, keeps, reader, tell, first, withinPads, unpadded, Astray, others, sumOver, tokens, Env.pr_eq_mean,
    Model.game, Model.play, Env.random, Prog.serve, Model.answer, Model.static, Log.Corrupt, Log.Started, Log.Noted, Log.add,
    Sessions.Desk.take, Sessions.Takes, Sessions.Padder.act, holds, Scheme.link, onOracles,
    Prog.via, lawWith, call, sample, bind, Prog.bind, pure, Functor.map]
  have one : ∀ {β : Type} {p : PMF β} {g : β → ENNReal}, (∀ a, g a = 1) → mean p g = 1 := fun h => by
    simp only [funext h, mean_const]
  refine (congrArg ENNReal.toReal (one fun _ => one fun _ => one fun _ => one fun _ => ind_pos ⟨?_, ?_⟩)).trans rfl
  · exact ⟨_, _, _, .inr (.inr (.inl ⟨rfl, rfl, rfl⟩)), List.mem_cons_self⟩
  intro H i r x y n a
  rw [filter_eq_empty_iff.2 fun j _ => not_not.2 ⟨by simp [Log.Corrupt], by simp +contextual⟩]; simp
end Resets.Toy
