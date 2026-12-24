import NistP.Small.Check.Shim
/-! # Functions that branch once more, on their status (not trusted: Small/Rust/Over.lean) -/
namespace NistP.Small.Text
open NistP.Edge NistP.Edge.Sym

def firsts (k : Nat) (g : Isa.Fn) : Isa.Fn := { g with outs := g.outs.take k }

/-- Says whether the status at the end of the path is a constant (a choice). -/
def settledAt (D : Dump) (a n : Nat) (π : List Bool) : Bool :=
  match Expect.along true (Expect.api { unit.toOps with cast := fun _ => (), get := fun _ => false, call := fun _ _ _ => false, num := fun _ => true, inp := fun _ => false } D.consts a n) π with
  | .ret _ (c :: _) => c
  | _ => false

/-- Both ways of a last test: the tests, the tested word and k cells.  One way returns 0; the other returns 1, with the same cells or zeros. -/
def bothWays (P : Program) (sums : List Sum) (u : Sum) (k : Nat) (π : List Bool) : Option Isa.Fn := do
  let t := π.length
  let f ← pathFn (pathEnv P rules sums u (π ++ [false])) u 1000000
  let g ← pathFn (pathEnv P rules sums u (π ++ [true])) u 1000000
  guard (f.outs.length == t + 1 + k + 1 && f.outs.drop (t + 1 + k) == [.c 0] && g.outs.length == t + 1 + k + 1 && g.outs.drop (t + 1 + k) == [.c 1] &&
    (g.outs.drop (t + 1) == .replicate k (.c 0) ++ [.c 1] && Word.sameFn .nil 0 (firsts (t + 1) g) (firsts (t + 1) f) || Word.sameFn .nil 0 (firsts (t + 1 + k) g) (firsts (t + 1 + k) f)))
  pure (firsts (t + 1 + k) f)

def oneWay (P : Program) (sums : List Sum) (u : Sum) (π : List Bool) : Option Isa.Fn := (pathFn (pathEnv P rules sums u π) u 1000000).bind (statusFirst π.length)

/-- The tests, the status and the cells of a path. -/
def eitherWay (P : Program) (sums : List Sum) (u : Sum) (k : Nat) (plain : Bool) (π : List Bool) : Option Isa.Fn :=
  if plain then oneWay P sums u π else (bothWays P sums u k π).orElse fun _ => oneWay P sums u π

/-- skip: units that are not taken by their summaries; loose: words made of the bytes of strings become calls of load; tidy: a search before the others;
more: functions that may be inlined to compare. -/
structure Ways where
  skip : List String := []
  loose : Bool := false
  tidy : Isa.Fn → Isa.Fn := id
  more : Nat → Bool := fun _ => false

def lastly (P : Program) (D : Dump) (T : Word.Table) (sums : List Sum) (z : Aids) (seam : Nat) (aids : Nat → Bool) (run : Nat → Option Nat) (o : Ways) (a length : Nat) (π : List Bool) : Option Isa.Fn := do
  let n := min length D.form.size
  let g ← eitherWay P (sums.filter (!o.skip.contains ·.name)) (entry D a length) (cellsOf (outBytes D.form.size a)) (settledAt D a n π) π
  let g' := o.tidy g
  let h := Seam.polish D seam run (fun key => 72 + key * (tableWords D a).2.1) (polish z (turn run (if o.loose then loads z ((sizes D a n).getD fun h => if h = 5 then 32 else D.form.size) g' else g')))
  let h ← Word.flatten .nil 0 h
  guard (Word.sameFn (Word.pickTable aids T 0) 4 g h)
  pure h

def lastlyOk (P : Program) (D : Dump) (T : Word.Table) (sums : List Sum) (z : Aids) (seam : Nat) (aids : Nat → Bool) (run : Nat → Option Nat) (wide : Nat → Nat)
    (le : Nat → Nat → Bool) (means : Nat → List Lane) (o : Ways) (a length : Nat) : Bool :=
  let n := min length D.form.size
  (Expect.paths (Expect.api unit D.consts a n)).all fun π => (lastly P D T sums z seam aids run o a length π).any fun h =>
    h.body.all (fun | .app f _ k => k == wide f | _ => true) && D.pathOk a n (givenOver D a n) le means run π h

end NistP.Small.Text
