import NistP.Small.Check.Last
/-! # What a call leaves, over all paths (not trusted: Small/Text/Forget.lean) -/
namespace NistP.Small.Text
open NistP.Edge NistP.Edge.Sym

def blind (k : Nat) (g : Isa.Fn) : Isa.Atom → Bool := let t := reached k g; fun | .n i => !t.getD i true | _ => true
def finalWord (g : Isa.Fn) : Option Isa.W := match g.outs.getLast? with | some (.c v) => some v | _ => none

/-- The paths of l spanned π make a whole tree.  A test is free of the first k inputs, or the last one before two constant statuses that differ.  The result stands for the tests of π. -/
def spanned (fn : List Bool → Option Isa.Fn) (l : List (List Bool)) (k first : Nat) (but : Nat → Bool) : Nat → List Bool → Option Isa.Fn
  | 0, _ => none
  | n + 1, π =>
    if l.contains π then (fn π).filter fun g => let t := blind k g
      Isa.wfBody g.nIn g.body && π.length < g.outs.length && (g.outs.dropLast.drop (π.length + first)).zipIdx.all fun x => but x.2 || t x.1
    else (spanned fn l k first but n (π ++ [true])).bind fun a => (spanned fn l k first but n (π ++ [false])).bind fun b =>
      if Word.sameFn .nil 0 (firsts (π.length + 1) a) (firsts (π.length + 1) b) && (blind k a (a.outs.getD π.length (.c 0)) ||
        l.contains (π ++ [true]) && l.contains (π ++ [false]) && (finalWord a).isSome && (finalWord b).isSome && finalWord a != finalWord b) then some a else none

/-- With the paths of function a, each with a last test of the status or without. -/
def leftOk (P : Program) (D : Dump) (sums : List Sum) (a n : Nat) (but : Nat → Bool) : Bool :=
  let u := entry D a n true
  let l := Expect.paths (Expect.api unit D.consts a n)
  [l.flatMap fun π => if settledAt D a n π then [π] else [π ++ [true], π ++ [false]], l].any fun l =>
    (spanned (fun π => pathFn (pathEnv P rules sums u π) u 1000000) l 27 (cellsOf (outBytes D.form.size a)) but 9 []).isSome

end NistP.Small.Text
