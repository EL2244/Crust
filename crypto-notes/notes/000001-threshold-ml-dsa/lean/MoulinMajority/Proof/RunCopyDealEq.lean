import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinMajority.Model.Task
namespace MoulinMajority
open Finset Moulin.Proof Shared.Games
open Moulin.Engine (nth)

theorem foldl_add_eq {α M : Type} [AddMonoid M] (f : α → M) (l : List α) (a : M) :
    l.foldl (fun s y => s + f y) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons y l ih => simp [ih, add_assoc]

end MoulinMajority
