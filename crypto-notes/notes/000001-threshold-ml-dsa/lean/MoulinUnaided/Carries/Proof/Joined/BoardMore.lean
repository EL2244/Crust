import MoulinUnaided.Carries.Proof.Joined.Board
import MoulinUnaided.Carries.Statement
noncomputable section
namespace MoulinUnaided.Joined
open Common Common.Threshold Common.Channels Moulin Classical Function
open Moulin.Engine (Crs World Tossed Top)
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same Prog.Below layout handed Engine.crs

variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ}
theorem real_wholeC (A : Attacker Q Z C R) (p : Prog Oracle Oracle.Answer Prop)
    (h : Prog.Same (Q := Oracle) (R := Oracle.Answer) (((after Q Z C R).realC (rules n)).play A) ((decide ·) <$> p)) :
    forgeryC Q n A = (Env.random Oracle.law).Pr p := (chance_realC _ _ _ _ h).trans (pr_decide ..).symm
end MoulinUnaided.Joined
