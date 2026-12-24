import NistP.Small.Check.Init
/-! # Curve::new on the portable machine (promised is part of the statement; the check is not trusted: Small/Port/Made.lean) -/
namespace NistP.Small.Port
open Isa NistP.Edge.Sym NistP.Small.Text

/-- Places and values: the curve, its programs, the combs, and the status. -/
def promised (D : Dump) (head : List Nat × List Nat) (combs : List W) : List (Nat × W) :=
  ((head.1 ++ head.2.take (Rust.used D)).zipIdx.map fun x => (x.2, .ofNat 64 x.1)) ++ (combs ++ [(0 : W)]).zipIdx.map fun (x : W × Nat) => let n := Seam.words D 0; (head.1.length + head.2.length + if x.2 < n then x.2 else x.2 - n + Init.up n, x.1)

/-- Both tests on the curve give 1.  All functions of T are put in, on constants. -/
def makesOk (P : Edge.Program) (D : Dump) (T : Word.Table) (jobs : List Job) (head : List Nat × List Nat) (combs : List W) : Bool :=
  let u := Init.entry D (head.1.length + head.2.length)
  let l := promised D head combs
  unitsOk P T jobs && combs.length == Seam.words D 0 + Seam.words D 1 &&
    (pathFn (pathEnv P rules ((jobs.map (·.sum)).filter fun v => ["mul", "sqr", "add", "sub", "set", "get", "canonical", "inverse", "zero"].contains v.name) u [true, true]) u 1000000).any fun g =>
      let o := g.outs.toArray
      Word.sameFn (Word.pickTable (fun _ => true) T 0) 40 { g with outs := g.outs.take 2 ++ l.map fun x => o.getD (2 + x.1) (.c 0) } ⟨g.nIn, [], [.c 1, .c 1] ++ l.map (.c ·.2)⟩ &&
        2 ≤ o.size && l.all (2 + ·.1 < o.size)

end NistP.Small.Port
