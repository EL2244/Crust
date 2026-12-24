import NistP.Small.Check.Judge
/-! # Straight pieces with their products in place, as X86/turns.py cuts them (hints; not trusted) -/
namespace NistP.Small.X86.Ifma
open Isa.Sym

/-- A base: classes and lengths of its arguments and of its result, and its value -/
structure Link where
  ins : List (Nat × Nat)
  out : Nat × Nat
  e : Expr

/-- The places of groups of these lengths, one behind the other -/
def behind : Nat → List Nat → List (List Nat)
  | _, [] => []
  | n, k :: r => List.range' n k :: behind (n + k) r
def Link.groups (x : Link) : List (Nat × List Nat) := (x.ins.map (·.1)).zip (behind 0 (x.ins.map (·.2)))
def Link.lane (x : Link) : Lane := { name := "", ins := x.groups.map fun a => .elem a.1 a.2, outs := [.elem x.out.1 (List.range x.out.2) x.e] }

/-- A piece: the elements that it takes, the calls of links (arguments from 2^20 on are results of links), and the elements that it gives -/
structure Turn where
  name : String
  fixed : List (Watch × Nat) := []      -- places that hold constants
  ins : List (Nat × List Watch) := []
  parts : List (Nat × List Nat × Nat) := []
  outs : List (Nat × List Nat × List Watch) := []
  lanes : List (List Nat × List Nat) := []      -- which of those give which

/-- One lane from the arguments to all results -/
def oneLane (ins : List (Nat × List Nat)) (parts : List Part) (picks : List (Nat × List Nat)) : Judge :=
  .chain parts (picks.flatMap (·.2)) [(ins, (picks.map (·.1)).zip (behind 0 (picks.map (·.2.length))))]

end NistP.Small.X86.Ifma
