import Sylvanite.Proof.Math.Tokens.Trace
/-! Proof of `OncePerVisit`: only the start of an operation changes the note that a token was looked for. -/
namespace Sylvanite.Tok.Client
variable {L : Lib} {N A W : Type} {c : Config L} {o : Obj L N A W}

/-- Only the start of an operation changes the note that a token was looked for. -/
theorem shown_step {m : Memory} (a : At L N A) (ev : Event N A W) : (step c m a ev).1.shown = m.shown := by
  cases a <;> simp only [step, orStop, orRefund, listed, needKey, haveKey, keyGet, blinded, retry, refund] <;>
    (repeat' split) <;> first | rfl | (rename_i e; cases e <;> rfl) | skip
  all_goals first | (unfold finish; split <;> rfl) | (generalize (pick _ _ _).1 = x; cases x <;> rfl)

theorem oncePerVisit (L N A W) : OncePerVisit L N A W := by
  refine fun c o => ⟨fun mv h => ?_, fun field origin now => ?_⟩
  · cases mv with
    | got ev => simpa only [Obj.move, shown_step] using h
    | begin op f og now => simp only [Obj.move, start]; (repeat' split) <;> first | exact h | rfl
  · simp only [Obj.move, start, show ¬ (0 = 3) by decide, if_false, if_true]
    (repeat' split) <;> first | exact ⟨_, rfl⟩ | exact fun _ => rfl | exact nofun | contradiction

end Sylvanite.Tok.Client
