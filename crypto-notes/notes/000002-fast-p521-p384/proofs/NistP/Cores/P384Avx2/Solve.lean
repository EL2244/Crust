import NistP.Arith.Hint.Field
import NistP.Arith.SlpEquivFind
import NistP.Arith.CertData
import NistP.Word.Table
/-!
# Routines whose calls of multiplications need a specification for each range of operands

A multiplication in double-precision floating point is right only for operands in narrow ranges, which differ from call to call.  `solve` (not trusted)
follows each routine and finds a specification of the multiplication at each call; `check` checks all of it.
-/
namespace NistP.Cores.Boxes
open Isa NistP.Arith NistP.Word

/-- A specification of a function that calls nothing, with its certificate. -/
abbrev Leaf := Nat × Spec × List Cmd × Final

/-- Function `fn` is to map `inp` to `out` and to compute `chain`. -/
structure Job where
  fn : Nat
  inp : Side
  out : Side
  chain : Chain
  deriving Inhabited

def fnAt (t : Table) (i : Nat) : Fn := (t.getD i none).getD default

def check (m : Nat) (t : Table) (jobs : List Job) (s : List Leaf × List Cert) : Bool :=
  s.1.all (fun l => (t.getD l.1 none).isSome && Arith.check l.2.1 [] (fnAt t l.1) l.2.2.1 l.2.2.2) &&
  jobs.zipIdx.all fun j => (s.2.getD j.2 default).check m j.1.inp j.1.out (s.1.map fun l => (l.1, l.2.1)) (fnAt t j.1.fn) j.1.chain

/-- The certificate of `l` on other inputs, with the ranges of results that it gives. -/
def replay (t : Table) (i : Side) (l : Leaf) : Option (Spec × List Cmd × Final) := do
  let f := fnAt t l.1
  let sp := { l.2.1 with inp := i }
  let s ← Arith.run ⟨sp, f.nIn, []⟩ l.2.2.1 (initSt sp f)
  let ws ← sp.out.words.mapM fun e => ((listAt f.outs e.1).bind s.ofAtom).map fun x => (e.1, x.r)
  let sp := { sp with out := { sp.out with words := ws } }
  if Arith.check sp [] f l.2.2.1 l.2.2.2 then some (sp, l.2.2) else none

open FPoly EquivFind in
/-- Hints for `slpEquiv`: a line is matched with a line of the chain whose products have proportional values at two points. -/
def matchLines (m : Nat) (q : Slp) (t : Chain) : EquivHints := Id.run do
  let (defs, vs) := Chain.cut (vars m 0 q.nIn) (vars m 0 q.nIn) t.apps []
  let val := fun (v : Array Nat) (p : Terms) => p.foldl (fun s (a, c) => (s + a.foldl (fun x i => x * v[i]! % m) c) % m) 0
  let point := fun (g : Nat) => (defs.drop q.nIn).foldl (fun v d => v.push (val v d.t))
    ((Array.range q.nIn).map fun i => powMod m g ((i + 3) * (i + 5) * 1000003))
  let (u, w) := (point 5, point 7)
  let high := fun (p : Terms) => p.filter (·.1.length ≥ 2)
  let key := fun (p : Terms) => val u p * powMod m (val w p) (m - 2) % m
  let mut known : Std.HashMap Nat Nat := {}
  for (d, k) in defs.zipIdx.drop q.nIn do
    if !(high d.t).isEmpty then known := known.insertIfNew (key (high d.t)) k
  let mut env := vars m 0 q.nIn
  let mut hs := #[]
  for e in q.lines do
    let p : FPoly m := e.eval env
    let x := high p.t
    let hint : Option EquivHint := do
      if x.isEmpty then none
      let k ← known[key x]?
      let d := (defs.getD k default).t
      let c := val u x * powMod m (val u (high d)) (m - 2) % m
      let low := fun (p : Terms) => p.filter (·.1.length < 2)
      let r := add m (low p.t) (mulTerm m [] c (var k - (⟨low d⟩ : FPoly m)).t)
      pure ⟨r, ← expansions m q.nIn defs none (p - ⟨r⟩).t []⟩
    env := env ++ [(hint.map (⟨·.form⟩)).getD p]
    hs := hs.push hint
  return ⟨[], hs.toList, (q.outs.zip t.outs).map fun (i, e) =>
    (expansions m q.nIn defs none (env.getD i ((0 : Int) : FPoly m) - e.eval vs).t []).getD []⟩

/-- `shapes`: functions with the sides of typical calls. -/
def solve (m : Nat) (t : Table) (run : Nat → List W → List W) (shapes : List (Nat × Side × Side)) (jobs : List Job) :
    List Leaf × List Cert × List String := Id.run do
  let fresh := fun (f : Nat) (i o : Side) =>
    match Hint.search ⟨m, i, o, default⟩ true [] run (fnAt t f) with
    | .ok r => if r.complete then some (r.spec, r.cert, r.final) else none
    | .error _ => none
  let first : List Leaf := shapes.filterMap fun s => (fresh s.1 s.2.1 s.2.2).map fun r =>
    (s.1, r.1, r.2.1.map (fun | .fok a b c k u i => .fok a b c k (u + 8) i | c => c), r.2.2)   -- room for other ranges
  let leaf := fun (f : Nat) (i : Side) =>
    (first.filter (·.1 == f)).findSome? (replay t i) <|> (shapes.lookup f).bind fun o => fresh f i o.2
  let mut leaves := first
  let mut certs := []
  let mut log := []
  for j in jobs do
    match Hint.search ⟨m, j.inp, j.out, default⟩ true (leaves.map fun l => (l.1, l.2.1)) run (fnAt t j.fn) { grow := some leaf } with
    | .error e => certs := certs ++ [default]; log := log ++ [e]
    | .ok r =>
      leaves := leaves ++ r.grown.toList
      let h := matchLines m r.spec.prog j.chain
      let h := if slpEquiv m r.spec.prog j.chain h then h else EquivFind.find m r.spec.prog j.chain
      certs := certs ++ [⟨r.spec.prog, r.cert, r.final, h⟩]
      log := log ++ [if r.complete then "" else "\n".intercalate r.log.toList]
  pure (leaves, certs, log)

partial def runTable (t : Array (Option Fn)) (i : Nat) (x : List W) : List W :=
  match t[i]? with
  | some (some f) => let v := Hint.nodeArray (runTable t) f x; f.outs.map (·.eval (Hint.lookup v))
  | _ => []

def solution (m : Nat) (t : Table) (shapes : List (Nat × Side × Side)) (jobs : List Job) : List Leaf × List Cert :=
  let r := solve m t (runTable t.toArray) shapes jobs
  (r.1, r.2.1)

end NistP.Cores.Boxes
