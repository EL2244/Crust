import NistP.GoSmall.Check.SsaRun
import Std.Data.HashSet
/-! # Runs by compiled code, for trials and reports (no theorem rests on this) -/
namespace NistP.GoSmall.Trace.Ssa
open Isa.Sym

/-- The tree, `depth` forks deep (0 in `tryRun`: to the end), and the places of the code that is run. -/
unsafe def tryAux (P : Linked) (all : Bool) : Nat → S → Std.HashSet USize → Except String (Tree × Std.HashSet USize)
  | 0, _, seen => if all then throw "no end" else pure (.more, seen)
  | depth + 1, s, seen =>
    let seen := seen.insert (ptrAddrUnsafe s.now.code)
    match step P s with
    | .go t => tryAux P all (depth + 1) t seen
    | .ask c h y n => do
      let (a, seen) ← tryAux P all depth y seen
      let (b, seen) ← tryAux P all depth n seen
      pure (.fork c.reverse h a b, seen)
    | .ret c v => pure (.ret c.reverse v, seen)
    | .more => pure (.more, seen)
    | .stuck e => throw e

/-- The blocks of all functions, as f#0, f#1, … -/
def blocks (P : Linked) : List (String × List I) :=
  (List.range 1000).flatMap fun i => (P.funcs.get i).toList.flatMap fun f => (List.range 200).filterMap fun j => (f.blocks.get j).map (s!"{f.name}#{j}", ·)

/-- The blocks that are not entered in functions that are, with their instructions. -/
def dead (P : Linked) (entered : List String) : List (String × String) :=
  let entered := Std.HashSet.ofList entered
  (blocks P).filterMap fun (n, code) => if entered.contains n || !entered.contains ((n.splitOn "#")[0]! ++ "#0") then none else some (n, named (repr code).pretty)
where named (s : String) : String := match s.splitOn "V.func " with      -- functions by name
  | a :: r => r.foldl (fun t x => let i := x.takeWhile Char.isDigit; t ++ ((P.funcs.get i.toNat!).map (·.name)).getD "?" ++ (x.dropWhile Char.isDigit).toString) a
  | [] => s

/-- The same code, each block at a place of its own: compiled code shares equal blocks. -/
def unshared (b : Trie (List I)) : Trie (List I) := (List.range 200).foldl (fun t j => match b.get j with | some c => t.set j c.reverse.reverse | none => t) .nil

unsafe def tryImpl (Q : Linked) (s : S) (depth : Nat) : Except String (Tree × List String) := do
  let places (b : Trie (List I)) := (List.range 200).filterMap fun j => (b.get j).map fun c => ptrAddrUnsafe c
  let numbers := (List.range 1000).filter fun i => (Q.funcs.get i).isSome
  let P := { Q with funcs := numbers.foldl (fun t i => let f := (Q.funcs.get i).get!; t.set i { f with blocks := unshared f.blocks }) .nil }
  let some main := numbers.find? fun i => places (Q.funcs.get i).get!.blocks == places s.now.blocks | throw "no start"
  let first := (P.funcs.get main).get!.blocks
  let s := { s with now := { s.now with code := (first.get 0).getD [], blocks := first } }
  let (t, seen) ← tryAux P (depth == 0) (if depth == 0 then 20 else depth) s {}
  pure (t, ((blocks P).filter fun b => seen.contains (ptrAddrUnsafe b.2)).map (·.1))

instance : Inhabited (Except String (Tree × List String)) := ⟨.error ""⟩
@[implemented_by tryImpl] opaque tryRun (P : Linked) (s : S) (depth : Nat) : Except String (Tree × List String)

end NistP.GoSmall.Trace.Ssa
