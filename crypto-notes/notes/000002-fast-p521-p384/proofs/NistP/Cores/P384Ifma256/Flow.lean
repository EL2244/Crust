import NistP.Arith.SlpEquiv
import NistP.Arith.Net
/-!
# Flows: formulas and selections, one after the other

A flow applies straight-line programs and selects among elements by bits of an element.  It describes a whole
scalar multiplication on residues.  `Flow.realised` checks that a list of facts about the machine code's
intermediate elements (`Net.FStep`) implies that the code computes a given flow.
-/
namespace NistP
open NistP.Arith.Net Isa.Sym FPoly

inductive Item where
  | app (s : Slp) (args : List Expr)
  | pick (lo len : Nat) (x : Expr) (alts : List Expr)    -- the alternative numbered by bits lo .. lo+len-1 of x
  deriving Repr, DecidableEq, Inhabited

structure Flow where
  nIn : Nat
  items : List Item
  outs : List Expr
  deriving Repr, DecidableEq, Inhabited

section
variable {R : Type} [Add R] [Sub R] [Neg R] [Mul R] [IntCast R]

def pickOf (val : R → Nat) (lo len : Nat) (x : R) (alts : List R) : R :=
  alts.getD ((val x >>> lo) % 2 ^ len) ((0 : Int) : R)

def Item.eval (val : R → Nat) (env : List R) : Item → List R
  | .app s a => s.eval (a.map (·.eval env))
  | .pick lo len x alts => [pickOf val lo len (x.eval env) (alts.map (·.eval env))]

def Flow.run (val : R → Nat) (env : List R) : List Item → List R
  | [] => env
  | i :: r => Flow.run val (env ++ i.eval val env) r

def Flow.eval (val : R → Nat) (f : Flow) (x : List R) : List R := f.outs.map (·.eval (Flow.run val x f.items))
end

/-- The flow that applies one program. -/
def Slp.flow (s : Slp) : Flow :=
  ⟨s.nIn, [.app s ((List.range s.nIn).map .var)], (List.range s.outs.length).map fun i => .var (s.nIn + i)⟩

namespace Flow
variable {m : Nat}

/-- A selection whose result has a name. -/
structure Known (m : Nat) where
  lo : Nat
  len : Nat
  x : FPoly m
  alts : List (FPoly m)
  res : FPoly m

def same (p q : FPoly m) : Bool := (p - q).t.isEmpty

def sames : List (FPoly m) → List (FPoly m) → Bool
  | [], [] => true
  | p :: a, q :: b => same p q && sames a b
  | _, _ => false

def findKnown (lo len : Nat) (x : FPoly m) (alts : List (FPoly m)) : List (Known m) → Option (FPoly m)
  | [] => none
  | k :: r => if k.lo = lo ∧ k.len = len ∧ same k.x x ∧ sames k.alts alts then some k.res else findKnown lo len x alts r

def symRun (ks : List (Known m)) (env : List (FPoly m)) : List Item → Option (List (FPoly m))
  | [] => some env
  | .app s a :: r => symRun ks (env ++ s.eval (a.map (·.eval env))) r
  | .pick lo len x alts :: r =>
    (findKnown lo len (x.eval env) (alts.map (·.eval env)) ks).bind fun p => symRun ks (env ++ [p]) r

def linTerms (N : Nat) : List (Nat × Int) → FPoly m → Option (FPoly m)
  | [], acc => some acc
  | (i, c) :: r, acc => if i < N then linTerms N r (acc + (c : FPoly m) * var i) else none

def linPoly (N : Nat) (l : Lin) : Option (FPoly m) := linTerms N l.terms (l.c : FPoly m)

def linPolys (N : Nat) : List Lin → Option (List (FPoly m))
  | [] => some []
  | l :: r => (linPoly N l).bind fun p => (linPolys N r).map (p :: ·)

/-- What is fixed: the elements of the code are the indeterminates below `N`. -/
structure Ctx where
  N : Nat
  flows : List Flow
  steps : Trie FStep

/-- The zero that result `k` of step `s` gives. -/
def fact (c : Ctx) (ks : List (Known m)) (s k : Nat) : Option (FPoly m) :=
  (c.steps.get s).bind fun st => (c.flows[st.id]?).bind fun f => (linPolys c.N st.args).bind fun a =>
    (symRun ks a f.items).bind fun env => (f.outs[k]?).bind fun e =>
      if st.id < 2 ^ 20 ∧ k < st.n ∧ st.base + k < c.N then some (e.eval env - var (st.base + k)) else none

/-- Another form of a polynomial, and the multiples of zeros (step, result, factor) that lead to it. -/
abbrev Rw := Option (Terms × List (Nat × Nat × Terms))

def subFacts (c : Ctx) (ks : List (Known m)) : List (Nat × Nat × Terms) → FPoly m → Option (FPoly m)
  | [], p => some p
  | (s, k, a) :: r, p => (fact c ks s k).bind fun z => subFacts c ks r (p - ⟨a⟩ * z)

def rewrite (c : Ctx) (ks : List (Known m)) (p : FPoly m) : Rw → Option (FPoly m)
  | none => some p
  | some (q, z) => (subFacts c ks z p).bind fun d => if same d ⟨q⟩ then some ⟨q⟩ else none

def rewrites (c : Ctx) (ks : List (Known m)) : List (FPoly m) → List Rw → Option (List (FPoly m))
  | [], _ => some []
  | p :: r, h => (rewrite c ks p (h.headD none)).bind fun q => (rewrites c ks r h.tail).map (q :: ·)

def lines (c : Ctx) (ks : List (Known m)) (env : List (FPoly m)) : List Expr → List Rw → Option (List (FPoly m))
  | [], _ => some env
  | e :: r, h => (rewrite c ks (e.eval env) (h.headD none)).bind fun q => lines c ks (env ++ [q]) r h.tail

inductive Hint where
  | whole (args : List Rw) (s : Nat)        -- the step applies the same program to the same arguments
  | lines (args : List Rw) (l : List Rw)    -- line by line
  | picked (args : List Rw) (s : Nat)       -- the step makes the same selection
  | named                                   -- the selection is an indeterminate of its own
  deriving Repr, Inhabited

def item (c : Ctx) (ks : List (Known m)) (env : List (FPoly m)) : Item → Hint → Option (List (Known m) × List (FPoly m))
  | .app q a, .whole h s => (c.steps.get s).bind fun st => (linPolys c.N st.args).bind fun b =>
      (rewrites c ks (a.map (·.eval env)) h).bind fun a =>
      if st.id < 2 ^ 20 ∧ c.flows[st.id]? = some q.flow ∧ sames a b ∧ b.length = q.nIn ∧ st.n = q.outs.length ∧
          st.base + st.n ≤ c.N then some (ks, vars m st.base st.n) else none
  | .app q a, .lines h l => (rewrites c ks (a.map (·.eval env)) h).bind fun a =>
      (lines c ks a q.lines l).map fun e => (ks, q.outs.map fun i => e.getD i ((0 : Int) : FPoly m))
  | .pick lo len x alts, .picked h s => (c.steps.get s).bind fun st => (linPolys c.N st.args).bind fun b =>
      (rewrites c ks ((x :: alts).map (·.eval env)) h).bind fun a =>
      if st.id = 2 ^ 20 + 128 * lo + len ∧ len < 128 ∧ sames a b ∧ st.n = 1 ∧ st.base < c.N then some (ks, [var st.base]) else none
  | .pick lo len x alts, .named =>
      some (⟨lo, len, x.eval env, alts.map (·.eval env), var (c.N + env.length)⟩ :: ks, [var (c.N + env.length)])
  | _, _ => none

def allItems (c : Ctx) (ks : List (Known m)) (env : List (FPoly m)) :
    List Item → List Hint → Option (List (Known m) × List (FPoly m))
  | [], _ => some (ks, env)
  | _ :: _, [] => none
  | i :: r, h :: hs => (item c ks env i h).bind fun x => allItems c x.1 (env ++ x.2) r hs

/-- If the steps hold, those with a number below the length of `flows` computing these flows, then the forms
`res` are the results of `t` at the forms `ins`. -/
def realised (m N : Nat) (flows : List Flow) (steps : List FStep) (t : Flow) (ins res : List Lin)
    (hs : List Hint) (ho : List Rw) : Bool :=
  let c : Ctx := ⟨N, flows, Trie.ofList steps⟩
  Nat.blt 0 m &&
  match (linPolys N ins : Option (List (FPoly m))), (linPolys N res : Option (List (FPoly m))) with
  | some a, some b =>
    match allItems c [] a t.items hs with
    | some (ks, env) =>
      match rewrites c ks (t.outs.map (·.eval env)) ho with
      | some o => sames o b
      | none => false
    | none => false
  | _, _ => false

end Flow
end NistP
