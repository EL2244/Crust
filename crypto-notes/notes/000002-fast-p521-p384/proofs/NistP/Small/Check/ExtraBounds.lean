import NistP.Small.Check.Refs
import NistP.Small.Check.Judge
/-! # CHECK and REDUCE with a bound that is an input (not trusted: Small/Extra/AnyBound.lean) -/
namespace NistP.Small
open Isa Isa.Sym

def reduceAny : Fn :=
  ⟨18, (List.range 9).flatMap (fun i => [Op.sbb, .borrow 64].map fun o => .op o (.n i) (.n (9 + i)) (if i = 0 then .c 0 else .n (17 + 2 * i))) ++
    (List.range 9).map (fun i => .op .mux (.n 35) (.n i) (.n (18 + 2 * i))), (List.range 9).map fun i => .n (36 + i)⟩

def checkAny : Fn :=
  let o (a b : Nat) : Stmt := .op .or (.n a) (.n b) (.c 0)
  ⟨19, (List.range 9).map (fun i => .op (.borrow 64) (.n (1 + i)) (.n (10 + i)) (if i = 0 then .c 0 else .n (18 + i))) ++
    [.op .sbb (.c 0) (.c 0) (.n 27), o 1 9, o 3 29, o 5 30, o 7 31, o 2 4, o 6 33, o 8 34, o 32 35, .op .mux (.n 36) (.n 28) (.c 0), .op .and (.n 0) (.n 37) (.c 0)], [.n 38]⟩

def boundFn (check : Bool) : Fn := if check then checkAny else reduceAny
def boundLane (check : Bool) : Lane :=
  if check then { name := "check", ins := [.data 0 [0], .data 0 (List.range' 1 9), .data 0 (List.range' 10 9)], outs := [.data 0 (List.range 1) 0] }
  else { name := "reduce", ins := [.data 0 (List.range' 9 9), .data 0 (List.range' 0 9)], outs := [.data 0 (List.range 9) 0] }

/-- The test of the other units, or this one. -/
def orBound {J : Type} (test : J → Trie Fn → Fn → Option (List Lane × Fn)) : J ⊕ Bool → Trie Fn → Fn → Option (List Lane × Fn)
  | .inl j, t, f => test j t f
  | .inr k, t, f => if f.outs.length == (boundFn k).outs.length && alike t 8 f (boundFn k) then some ([boundLane k], f) else none

end NistP.Small
