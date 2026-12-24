import NistP.Cores.P384Ifma256.Flow
import NistP.Arith.SlpEquivFind
import Isa.Found
import Std.Data.HashMap
/-! # Search for the hints of `Flow.realised` (not trusted) -/
namespace NistP.Flow
open NistP.Arith.Net Isa.Sym FPoly Std

variable {m : Nat}

/-- A zero, as a combination of the zeros of the steps. -/
structure Zero (m : Nat) where
  p : FPoly m
  d : List (Nat × Nat × FPoly m)
  deriving Inhabited

def addD (c : FPoly m) (a b : List (Nat × Nat × FPoly m)) : List (Nat × Nat × FPoly m) :=
  b.foldl (fun a (s, k, x) =>
    if a.any (fun e => e.1 == s && e.2.1 == k) then a.map fun e => if e.1 == s && e.2.1 == k then (s, k, e.2.2 + c * x) else e
    else (s, k, c * x) :: a) a

/-- `p` less what has been taken off so far. -/
def Zero.take (a : Zero m) (c : FPoly m) (b : Zero m) : Zero m := ⟨a.p - c * b.p, addD c a.d b.d⟩

structure Tables (m : Nat) where
  rows : HashMap Mon (List (Zero m)) := {}
  alias : HashMap Nat (Zero m) := {}       -- u - (a linear form)

def scalar (c : Nat) : FPoly m := ⟨[([], c)]⟩
def ratio (m a b : Nat) : Nat := a * EquivFind.powMod m b (m - 2) % m

partial def unalias (t : Tables m) (r : Zero m) : Zero m :=
  match r.p.t.findSome? fun (a, _) => a.find? t.alias.contains with
  | none => r
  | some u =>
    let cof : FPoly m := (r.p.t.filter (·.1.contains u)).foldl (fun acc (a, c) => acc + ⟨[(a.erase u, c)]⟩) ⟨[]⟩
    unalias t (r.take cof t.alias[u]!)

def settled (N : Nat) (p : FPoly m) : Bool := linear p.t && below N p.t

partial def reduce (N : Nat) (t : Tables m) (r : Zero m) : Zero m :=
  if settled N r.p then r else
  match r.p.t.getLast? with
  | none => r
  | some (a, c) =>
    let tries := (t.rows.getD a []).map fun z => r.take (scalar (ratio m c z.p.t.getLast!.2)) z
    match tries with
    | [] => r
    | x :: l => reduce N t (l.foldl (fun b y => if y.p.t.length < b.p.t.length then y else b) x)

def tables (c : Ctx) (ks : List (Known m)) (steps : List FStep) : Tables m := Id.run do
  let mut t : Tables m := {}
  for (st, s) in steps.zipIdx do
    for k in [0:st.n] do
      if let some z := fact c ks s k then
        -- the invariant: p = z - (what was taken off); as a zero, p = z - sum
        let r := unalias t ⟨z, []⟩
        let own := fun (r : Zero m) => (⟨r.p, addD (-(scalar 1)) [(s, k, scalar 1)] r.d⟩ : Zero m)
        let q := reduce c.N t r
        if settled c.N q.p then
          let z := own q
          t := { t with alias := t.alias.insert (st.base + k) ⟨-z.p, addD (-(scalar 1)) [] z.d⟩ }
        else
          let a := r.p.t.getLast!.1
          t := { t with rows := t.rows.insert a (own r :: t.rows.getD a []) }
  pure t

def rw (N : Nat) (t : Tables m) (p : FPoly m) : Rw × FPoly m :=
  let r := reduce N t (unalias t ⟨p, []⟩)
  if r.d.isEmpty || !settled N r.p then (none, p) else (some (r.p.t, r.d.map fun (s, k, x) => (s, k, x.t)), r.p)

/-- Rewrites `p` to the form `q`. -/
def rwTo (N : Nat) (t : Tables m) (p q : FPoly m) : Option Rw :=
  let r := reduce N t (unalias t ⟨p - q, []⟩)
  if !r.p.t.isEmpty then none else if r.d.isEmpty then some none else some (some (q.t, r.d.map fun (s, k, x) => (s, k, x.t)))

/-- All selections among constants, with the names that they will get. -/
def allNamed (N : Nat) (a : List (FPoly m)) : List Item → Nat → List (Known m)
  | [], _ => []
  | .app q _ :: r, k => allNamed N a r (k + q.outs.length)
  | .pick lo len x alts :: r, k =>
    (if alts.all (· matches .const _) then [⟨lo, len, x.eval a, alts.map (·.eval a), var (N + k)⟩] else []) ++ allNamed N a r (k + 1)

def find (m N : Nat) (flows : List Flow) (steps : List FStep) (t : Flow) (ins res : List Lin) :
    Except String (List Hint × List Rw) := do
  let c : Ctx := ⟨N, flows, Trie.ofList steps⟩
  let some (a : List (FPoly m)) := linPolys N ins | throw "inputs"
  let some (b : List (FPoly m)) := linPolys N res | throw "results"
  let mut env := a
  let mut ks : List (Known m) := []
  let mut tb : Option (Tables m) := none
  let mut hs := #[]
  let picks := steps.zipIdx.filter (·.1.id ≥ 2 ^ 20)
  for i in t.items do
    let named := match i with
      | .pick _ _ _ alts => alts.all (· matches .const _)
      | _ => false
    if tb.isNone then tb := some (tables c (allNamed N a t.items a.length) steps)
    let T := tb.getD {}
    let h ← match i with
      | .app q x =>
        let r := (x.map (·.eval env)).map (rw N T)
        let mut e := r.map (·.2)
        let mut l := #[]
        for y in q.lines do
          let z := rw N T (y.eval e)
          if z.2.t.length > 600 then
            let j := (e.findIdx? (!linear ·.t)).getD 0
            throw s!"item {hs.size}, variable {j} = {repr (q.lines.getD (j - q.nIn) default)} is not found: {EquivFind.showTerms m e[j]!.t}"
          l := l.push z.1; e := e ++ [z.2]
        pure (Hint.lines (r.map (·.1)) (if q.outs.all fun o => linear (e.getD o default).t then l.toList else []))
      | .pick lo len x alts =>
        if named then pure .named else
        let v := (x :: alts).map (·.eval env)
        let some h := picks.findSome? fun (st, s) =>
            if st.id ≠ 2 ^ 20 + 128 * lo + len || st.args.length ≠ v.length then none else
            (linPolys N st.args).bind fun w => ((v.zip w).mapM fun (p, q) => rwTo N T p q).map (Hint.picked · s)
          | throw s!"no selection for item {hs.size}: {v.map (EquivFind.showTerms m ·.t)}"
        pure h
    let some x := item c ks env i h | throw s!"item {hs.size} refused"
    if x.2.any (·.t.length > 400) then throw s!"item {hs.size}: the results are not found: {x.2.map (EquivFind.showTerms m ·.t)}"
    ks := x.1; env := env ++ x.2; hs := hs.push h
  let T := tb.getD {}
  let ho ← ((t.outs.map (·.eval env)).zip b).mapM fun (p, q) => match rwTo N T p q with
    | some r => pure r
    | none => throw s!"result differs: {EquivFind.showTerms m p.t} / {EquivFind.showTerms m q.t}"
  pure (hs.toList, ho)

/-- Searches and checks. -/
def found (m N : Nat) (flows : List Flow) (steps : List FStep) (t : Flow) (ins res : List Lin) : Bool :=
  Isa.foundOk (fun _ => (find m N flows steps t ins res).toOption) fun
    | some h => realised m N flows steps t ins res h.1 h.2
    | none => false

end NistP.Flow
