import Std.Data.HashMap
import NistP.Arith.SlpEquiv
/-!
# Finding hints for `slpEquiv` (not trusted)

Every line of the program is reduced by the definitions of the chain's indeterminates, which are first
brought to echelon form.
-/
namespace NistP.EquivFind
open FPoly

def powMod (m b e : Nat) : Nat := Id.run do
  let mut r := 1; let mut b := b % m; let mut e := e
  while e > 0 do
    if e % 2 == 1 then r := r * b % m
    b := b * b % m; e := e / 2
  return r

/-- `a / b` for sorted monomials, if `b` divides `a`. -/
def monDiv : Mon → Mon → Option Mon
  | a, [] => some a
  | [], _ :: _ => none
  | x :: a, y :: b => if x == y then monDiv a b else if x < y then (monDiv a (y :: b)).map (x :: ·) else none

structure Reducer where
  lead : Mon
  rel : Terms          -- a polynomial that is zero, with leading coefficient 1
  used : List Nat      -- indeterminates whose definitions it is made of

def union (a b : List Nat) : List Nat := b.foldl (fun r x => if r.contains x then r else x :: r) a

partial def reduce (m : Nat) (rs : Array Reducer) (p : Terms) (used : List Nat) (fuel := 400) :
    Terms × List Nat :=
  if fuel == 0 || p.length > 1500 then (p, used) else
  let pick := p.reverse.findSome? fun (a, c) =>
    if a.length < 2 then none else
      (rs.findSome? fun r => if r.lead == a then some (r, [], c) else none) <|>
      (rs.findSome? fun r => (monDiv a r.lead).map fun q => (r, q, c))
  match pick with
  | none => (p, used)
  | some (r, q, c) => reduce m rs (add m p (mulTerm m q (m - c) r.rel)) (union used r.used) (fuel - 1)

def reducers (m nIn : Nat) (defs : List (FPoly m)) : Array Reducer := Id.run do
  let mut rs := #[]
  let mut k := nIn
  for d in defs.drop nIn do
    let (p, u) := reduce m rs (d - var k).t [k]
    match p.getLast? with
    | some (a, c) => if a.length ≥ 2 && p.length ≤ 400 then rs := rs.push ⟨a, mulTerm m [] (powMod m c (m - 2)) p, u⟩
    | none => pure ()
    k := k + 1
  return rs

/-- Expands the newest indeterminate (of the allowed ones) until nothing is left. -/
partial def expansions (m nIn : Nat) (defs : List (FPoly m)) (allowed : Option (List Nat)) (p : Terms)
    (acc : List (Nat × Nat)) : Option (List (Nat × Nat)) :=
  if p.isEmpty then some acc.reverse else
  if p.length > 1500 || (p.getLast?.map (·.1.length)).getD 0 > 24 then none else
  let top := p.foldl (fun t (a, _) => a.foldl (fun t x =>
    if x ≥ nIn && x + 1 > t && (allowed.map (·.contains x)).getD true then x + 1 else t) t) 0
  if top == 0 then none else expansions m nIn defs allowed (subst defs (top - 1) top p) ((top - 1, top) :: acc)

/-- The terms of degree two and more, divided by the leading coefficient, and that coefficient. -/
def monic (m : Nat) (p : Terms) : Terms × Nat :=
  let q := p.filter (·.1.length ≥ 2)
  let c := (q.getLast?.map (·.2)).getD 1
  (if c == 1 then q else mulTerm m [] (powMod m c (m - 2)) q, c)

def find (m : Nat) (q : Slp) (t : Chain) (keep : List (List Bool) := []) : EquivHints := Id.run do
  let (defs, vs) := Chain.cut (vars m 0 q.nIn) (vars m 0 q.nIn) t.apps keep
  let rs : Thunk (Array Reducer) := Thunk.mk fun _ => reducers m q.nIn defs
  let mut same : Std.HashMap Terms (Nat × Nat) := {}
  for (d, k) in defs.zipIdx.drop q.nIn do
    let (x, c) := monic m d.t
    if !x.isEmpty && !same.contains x then same := same.insert x (k, powMod m c (m - 2))
  let mut env := vars m 0 q.nIn
  let mut hs := #[]
  for e in q.lines do
    let p : FPoly m := e.eval env
    let (x, c) := monic m p.t
    if x.isEmpty && keep.all (·.all (!·)) then
      env := env ++ [p]; hs := hs.push none
      continue
    if let some (k, d) := same[x]? then
      let r := add m p.t (mulTerm m [] (c * d % m) (var k - defs.getD k default).t)
      env := env ++ [⟨r⟩]; hs := hs.push (some ⟨r, [(k, k + 1)]⟩)
      continue
    let (r, u) := reduce m rs.get p.t []
    if u.isEmpty then
      env := env ++ [p]; hs := hs.push none
    else
      match expansions m q.nIn defs (some u) (p - ⟨r⟩).t [] with
      | some ex => env := env ++ [⟨r⟩]; hs := hs.push (some ⟨r, ex⟩)
      | none => env := env ++ [p]; hs := hs.push none
  let outs := (q.outs.zip t.outs).map fun (i, e) =>
    (expansions m q.nIn defs none (env.getD i ((0 : Int) : FPoly m) - e.eval vs).t []).getD []
  return ⟨keep, hs.toList, outs⟩

/-- For messages: the number of terms and the degree of every line after reduction. -/
def report (m : Nat) (q : Slp) (t : Chain) (keep : List (List Bool) := []) : List (Nat × Nat) :=
  let h := find m q t keep
  let (defs, _) := Chain.cut (vars m 0 q.nIn) (vars m 0 q.nIn) t.apps keep
  match equivLines defs (vars m 0 q.nIn) q.lines h.lines with
  | none => []
  | some env => env.map fun p => (p.t.length, ((p.t.getLast?.map (·.1.length)).getD 0))

def small (m c : Nat) : String := Id.run do
  for d in [1, 2, 3, 4, 6, 8, 9, 12, 16, 24, 27, 32, 64, 128, 256, 512, 1024, 4096] do
    let x := c * d % m
    if x < 2 ^ 70 then return if d == 1 then s!"{x}" else s!"{x}/{d}"
    if m - x < 2 ^ 70 then return if d == 1 then s!"-{m - x}" else s!"-{m - x}/{d}"
  return "C"

def showTerms (m : Nat) (p : Terms) : String :=
  if p.isEmpty then "0" else
  " + ".intercalate ((p.take 12).map fun (a, c) => small m c ++ String.join (a.map fun v => s!"*a{v}")) ++
    (if p.length > 12 then " + .." else "")

/-- For messages: each result of the program and of the chain, in the indeterminates of the chain. -/
def explain (m : Nat) (q : Slp) (t : Chain) (keep : List (List Bool) := []) : String :=
  let h := find m q t keep
  let (defs, vs) := Chain.cut (vars m 0 q.nIn) (vars m 0 q.nIn) t.apps keep
  match equivLines defs (vars m 0 q.nIn) q.lines h.lines with
  | none => "hints refused"
  | some env =>
    String.join ((defs.zipIdx.drop q.nIn).map fun (d, i) => s!"  a{i} = {showTerms m d.t}\n") ++
    String.join ((q.outs.zip t.outs).zipIdx.map fun ((i, e), k) =>
      s!"  result {k}: code {showTerms m (env.getD i ((0 : Int) : FPoly m)).t}; formula {showTerms m (e.eval vs).t}\n")

end NistP.EquivFind
