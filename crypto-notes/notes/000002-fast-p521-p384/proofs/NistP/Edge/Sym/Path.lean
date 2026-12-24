import NistP.Edge.Sym.Check
/-! # A function along a path through its branches on data; constant data may hold pointers (not trusted: PathSound.lean) -/
namespace NistP.Edge.Sym
open Isa (W Fn Stmt Slice)
open Isa.Sym NistP.Word

/-- A piece of data as an object of words, or as it lies -/
def datum (d : Nat × List Init) : Obj × Option (Nat × Array Cell) :=
  match globOf d with
  | some o => (o, none)
  | none => (⟨0, 1, (d.2.flatMap Init.cells).length, false, .nil⟩, some (d.1, (d.2.flatMap Init.cells).toArray))
def globsFrom (l : List (Obj × Option (Nat × Array Cell))) : Trie Obj := .ofList (l.map (·.1))
def rawFrom : List (Obj × Option (Nat × Array Cell)) → Nat → Trie (Nat × Array Cell)
  | [], _ => .nil
  | (_, some x) :: r, g => (rawFrom r (g + 1)).set g x
  | _ :: r, g => rawFrom r (g + 1)
def anyGlobs (l : List (Nat × List Init)) : Trie Obj := globsFrom (l.map datum)
def rawOf (l : List (Nat × List Init)) : Trie (Nat × Array Cell) := rawFrom (l.map datum) 0

def pathEnv (P : Program) (rules : List Rule) (sums : List Sum) (u : Sum) (π : List Bool) : Env :=
  { funcs := P.funcs, globs := anyGlobs P.data, rules, sums, turns := [], caps := [], sets := [], nArg := u.objs.length, over := u.over, raw := rawOf P.data, path := π }

def strays : List (SV × Bool) → SV → BM SV
  | [], f => pure f
  | x :: r, f => do strays r (← op .or f (← bif x.2 then op .eqz x.1 (cst 0) else pure x.1))

/-- The results are the tested words, then those of the function. -/
def pathFn (E : Env) (u : Sum) (fuel : Nat) : Option Fn := do
  let (ins, outs, s) ← whole E u fuel
  let tests := s.tests.reverse
  guard (Nat.beq tests.length E.path.length)
  let (l, b) ← toAtoms (tests ++ outs) s.b
  let place := ins.zipIdx.foldr (fun x (t : Trie Slice) => match x.1 with | .n i => t.set i ⟨.n x.2, 0, 64⟩ | _ => t) .nil
  let h ← normAt false .nil 0 ⟨b.base, b.body, l⟩ ins.length ((List.range b.base).map fun i => (place.get i).toList)
  let _ ← (do check (← same s.fault (← strays (tests.zip E.path) (cst 0))); agrees h none ins (tests ++ outs) (cst 0) : BM Unit) s.b
  pure h

end NistP.Edge.Sym
