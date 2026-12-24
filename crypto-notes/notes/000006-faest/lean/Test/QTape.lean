import Test.Potluck.Common
import Faest.Spec.QProb
namespace Test
open Faest

/-- Run a quantum program without gates. Its register stays in a basis state `w`. -/
partial def qexecAt {m d : Nat} {α : Type} (H : Query → BitVec m) (tape : Nat → Nat) (p : QProg (RO m) m d α)
    (w : Fin d) (i : Nat) : IO α :=
  match p with
  | .pure a => pure a
  | .unif n k => qexecAt H tape (k (Fin.ofNat (n + 1) (tape i))) w (i + 1)
  | .query q k => qexecAt H tape (k (H q)) w i
  | .measure b k => qexecAt H tape (k (b w)) w i
  | .qquery x put _ k => qexecAt H tape k (put (H (x w)) w) i
  | .gate .. => throw (IO.userError "gate")

def qexec {m d : Nat} {α : Type} (H : Query → BitVec m) (tape : Nat → Nat) (p : QProg (RO m) m d α) : IO α :=
  if h : 0 < d then qexecAt H tape p ⟨0, h⟩ 0 else throw (IO.userError "empty register")

end Test
