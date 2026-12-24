import Prob.Pick
import Prob.First
/-! Substitution of queries in programs, and the results of programs. -/
namespace MlDsa.Cover
open Skel Skel.Dist Skel.Prog Classical

/-- Each query is answered by a program. -/
def subst {Q Q' A α : Type} (f : Q → Prog Q' A A) : Prog Q A α → Prog Q' A α
  | .ret x => .ret x
  | .ask q k => (f q).bind fun a => subst f (k a)
  | .coin d k => .coin d fun b => subst f (k b)
/-- All results of a program meet p. -/
def Rets {Q A α : Type} (p : α → Prop) : Prog Q A α → Prop
  | .ret x => p x
  | .ask _ k => ∀ a, Rets p (k a)
  | .coin d k => ∀ b, d.Supp b → Rets p (k b)
end MlDsa.Cover
