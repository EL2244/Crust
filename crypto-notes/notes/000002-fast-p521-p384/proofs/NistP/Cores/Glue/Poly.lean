import Isa.Found
import NistP.Cores.Glue.Check
import NistP.Arith.SlpEquivFind
/-!
# From steps to straight-line programs

The steps whose stages compute chains of formulas define their elements as polynomials in earlier elements.
With these definitions a straight-line program is followed line by line (`runs`), a selection is recognised as a
lookup in a list (`picks`), and a short sequence of steps is closed to one chain (`closes`).
-/
namespace NistP.Arith.Glue
open NistP.Arith.Net NistP.FPoly

/-- Definitions of the elements, and their forms with the linear definitions substituted. -/
structure Defs (m : Nat) where
  defs : List (FPoly m)
  rep : List (FPoly m)
  deriving Inhabited

variable {m : Nat}

def termsP (rep : List (FPoly m)) : List (Nat × Int) → FPoly m
  | [] => ((0 : Int) : FPoly m)
  | (i, c) :: r => ((c : Int) : FPoly m) * rep.getD i (var i) + termsP rep r

def Defs.lin (d : Defs m) (l : Lin) : FPoly m := termsP d.rep l.terms + ((l.c : Int) : FPoly m)

def reps : Nat → List (FPoly m) → List (FPoly m)
  | _, [] => []
  | k, p :: r => (if linear p.t then p else var k) :: reps (k + 1) r

def Defs.step (cs : List (Option Chain)) (d : Defs m) (s : FStep) : Defs m :=
  let new := match cs.getD s.id none with
    | some c => if s.id < 2 ^ 20 then c.eval (s.args.map d.lin) else vars m s.base s.n
    | none => vars m s.base s.n
  if s.base = d.defs.length ∧ s.base = d.rep.length then ⟨d.defs ++ new, d.rep ++ reps s.base new⟩ else d

def defsOf (m : Nat) (cs : List (Option Chain)) (nIn : Nat) (steps : List FStep) : Defs m :=
  steps.foldl (Defs.step cs) ⟨vars m 0 nIn, vars m 0 nIn⟩

def same (defs : List (FPoly m)) : List (FPoly m) → List (FPoly m) → List (List (Nat × Nat)) → Bool
  | [], [], _ => true
  | p :: r, q :: s, ex => sameAfter defs (ex.headD []) p q && same defs r s ex.tail
  | _, _, _ => false

/-- The program `q` takes `ins` to `outs`. -/
def runs (d : Defs m) (q : Slp) (ins outs : List Lin) (h : EquivHints) : Bool :=
  match equivLines d.defs (ins.map d.lin) q.lines h.lines with
  | some env => same d.defs (q.outs.map fun i => env.getD i ((0 : Int) : FPoly m)) (outs.map d.lin) h.outs
  | none => false

/-- The alternatives of the step are `c` times the entries of `tbl`. -/
def picks (d : Defs m) (s : FStep) (lo len : Nat) (x c : Lin) (tbl : List Lin) (ex : List (List (Nat × Nat))) : Bool :=
  s.id == pickId lo len && len < 128 && s.n == 1 && s.args.head? == some x &&
    same d.defs (s.args.tail.map d.lin) (tbl.map fun t => d.lin c * d.lin t) ex

def closes (m : Nat) (cs : List (Option Chain)) (steps : List FStep) (res : List Lin) (t : Chain) (depth : Nat) : Bool :=
  let d := defsOf m cs t.nIn steps
  same d.defs (res.map d.lin) (t.eval (vars m 0 t.nIn))
    (List.replicate res.length (List.replicate depth (t.nIn, d.defs.length)))

def runsTo (d : Defs m) (q : Slp) (ins : List (FPoly m)) (hs : List (Option EquivHint)) : Option (List (FPoly m)) :=
  (equivLines d.defs ins q.lines hs).map fun env => q.outs.map fun i => env.getD i ((0 : Int) : FPoly m)

/-! ## Hints (not trusted) -/

open EquivFind

def sameHints (d : Defs m) (p q : List (FPoly m)) : List (List (Nat × Nat)) :=
  (p.zip q).map fun (a, b) =>
    let free := fun x => (d.defs.getD x (var x)) == var x
    let rec go (fuel : Nat) (t : Terms) (acc : List (Nat × Nat)) : List (Nat × Nat) :=
      match fuel with
      | 0 => []
      | fuel + 1 =>
        let top := t.foldl (fun k (a, _) => a.foldl (fun k x => if x + 1 > k && !free x then x + 1 else k) k) 0
        if t.isEmpty then acc.reverse else if top == 0 || t.length > 400 then [] else
          go fuel (subst d.defs (top - 1) top t) ((top - 1, top) :: acc)
    go 12 (a - b).t []

def runsHints (d : Defs m) (q : Slp) (ins outs : List Lin) : EquivHints := Id.run do
  let rs := reducers m 0 d.defs
  let mut env := ins.map d.lin
  let mut hs := #[]
  for e in q.lines do
    let p : FPoly m := e.eval env
    let (r, u) := reduce m rs p.t []
    match (if u.isEmpty then none else expansions m 0 d.defs (some u) (p - ⟨r⟩).t []) with
    | some ex => env := env ++ [⟨r⟩]; hs := hs.push (some ⟨r, ex⟩)
    | none => env := env ++ [p]; hs := hs.push none
  return ⟨[], hs.toList, sameHints d (q.outs.map fun i => env.getD i ((0 : Int) : FPoly m)) (outs.map d.lin)⟩

def runs' (d : Defs m) (q : Slp) (ins outs : List Lin) : Bool := Isa.foundOk (fun _ => runsHints d q ins outs) (runs d q ins outs)

def picks' (d : Defs m) (s : FStep) (lo len : Nat) (x c : Lin) (tbl : List Lin) : Bool :=
  picks d s lo len x c tbl (sameHints d (s.args.tail.map d.lin) (tbl.map fun t => d.lin c * d.lin t))

def valueAt (m : Nat) (v : Array Nat) (p : Terms) : Nat :=
  p.foldl (fun s (a, c) => (s + a.foldl (fun t x => t * v.getD x 0 % m) c) % m) 0

/-- Values of the elements at a point that satisfies the definitions. -/
def sample (d : Defs m) : Array Nat :=
  d.defs.foldl (fun v p => v.push (if p == var v.size then powMod m (v.size + 5) 1000003 else valueAt m v p.t)) #[]

/-- An element that has the value of `p`, up to the sign. -/
def byValue (d : Defs m) (v : Array Nat) (p : FPoly m) : Option EquivHint := do
  let x := valueAt m v p.t
  let k ← v.findIdx? fun y => y == x || y + x == m
  let r : FPoly m := if v[k]! == x then var k else -var k
  let near := p.t.flatMap (·.1) |>.filter fun j => j < k && k ≤ j + 16
  let ex ← expansions m 0 d.defs (some (k :: near)) (p - r).t []
  pure ⟨r.t, ex⟩

def lineHints (rs : Array Reducer) (d : Defs m) (q : Slp) (ins : List (FPoly m)) : List (Option EquivHint) := Id.run do
  let mut env := ins
  let mut hs := #[]
  let v := Thunk.mk fun _ => sample d
  for e in q.lines do
    let p : FPoly m := e.eval env
    let (r, u) := reduce m rs p.t []
    let h : Option EquivHint := if u.isEmpty then none else (expansions m 0 d.defs (some u) (p - ⟨r⟩).t []).map (⟨r, ·⟩)
    let h := if linear ((h.map (·.form)).getD p.t) then h else byValue d v.get p <|> h
    env := env ++ [⟨(h.map (·.form)).getD p.t⟩]
    hs := hs.push h
  return hs.toList

/-- The results of a program, in the elements of the steps. -/
def runP (rs : Array Reducer) (d : Defs m) (q : Slp) (ins : List (FPoly m)) : Option (List (FPoly m)) :=
  runsTo d q ins (lineHints rs d q ins)

def sameNow (d : Defs m) (p q : List (FPoly m)) : Bool := same d.defs p q (sameHints d p q)

def sameP (d : Defs m) (p q : List (FPoly m)) : Bool := Isa.foundOk (fun _ => sameHints d p q) (same d.defs p q)

/-- The hints for programs that run one after the other, each on the results before and further operands (a search). -/
def chainHints (d : Defs m) (ins : List (FPoly m)) (qs : List (Slp × List (FPoly m))) : List (List (Option EquivHint)) :=
  let rs := reducers m 0 d.defs
  (qs.foldl (fun (s, H) (q, more) => let h := lineHints rs d q (s ++ more); ((runsTo d q (s ++ more) h).getD [], H ++ [h])) (ins, [])).2

/-- The element that a step selects from `c` times the list `tbl`, by bits of element `x`. -/
def pickP (d : Defs m) (steps : List FStep) (lo len x : Nat) (c : FPoly m) (tbl : List (FPoly m)) : Option (FPoly m) :=
  (steps.find? fun s => s.id == pickId lo len && len < 128 && s.n == 1 && s.args.head? == some (.var x) &&
    sameNow d (s.args.tail.map d.lin) (tbl.map (c * ·))).map fun s => var s.base

end NistP.Arith.Glue
