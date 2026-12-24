import Sylvanite.Proof.Impl.Tokens.DeskReal
/-! The loop over coins ends wherever the game runs it. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final Impl.Tok Gate Tok.Ind

/-- The objects of the game are in states of `Reach`. From these every path of the loop ends, and a loop that ends is one
round followed by the loop. -/
theorem loop_ends {T K St Sk E Q R} {M : Model Q R} {Λ} (F : Feed Λ) (l D P k ok)
    (I : sylvanite_core.scheme.Scheme T K St Sk E) (code) [sylvanite_core.Hasher] [Secrets] :
    Arisen k I code { now := (0, Λ.init) } ∧
    (∀ q w o, Arisen k I code w → (real (M := M) F l D P k ok I code q w).Gives o → Arisen k I code o.2) ∧
    (∀ d, Reach k I code d → ∀ b ev t, Comp.Halts (lap (M := M) I b t) (0, desk.resume I d ev t)) ∧
    ∀ b t s, Comp.Halts (lap (M := M) I b t) s →
      Comp.loop (lap (M := M) I b t) s = lap I b t s >>= Comp.proceed (Comp.loop (lap I b t)) :=
  ⟨fun _ _ e => (by cases e), fun q _ _ a => a.step q,
    fun d h _ ev t => (loop_eq_work (f := 17) le_rfl (rounds d h ev t)).1, fun _ _ _ => Comp.loop_eq⟩

end Sylvanite.Tok.Desk
