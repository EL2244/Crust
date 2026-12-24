import NistP.Arith.Spec
import Isa.Sym.Trie
/-!
# Linking stages at the level of residues

A long computation is a sequence of stages, each with a description of its input and output words
(`Side`) and a relation between the elements that they stand for.  `Net.check` follows the words from stage to
stage: it checks that ranges fit and that each input element is a linear form in earlier elements.
-/
namespace NistP.Arith.Net
open Isa Isa.Sym

/-- A linear form in the elements known so far. -/
structure Lin where
  terms : List (Nat × Int)
  c : Int := 0
  deriving DecidableEq, Repr, Inhabited

def Lin.var (i : Nat) : Lin := ⟨[(i, 1)], 0⟩

/-- Stage `id` takes `args` and defines the elements `base .. base + n - 1`. -/
structure FStep where
  id : Nat
  args : List Lin
  base : Nat
  n : Nat
  deriving DecidableEq, Repr, Inhabited

structure Step where
  f : FStep
  ins : List Atom
  outs : List Atom
  deriving DecidableEq, Repr, Inhabited

/-- A weighted sum of nodes, each read from a lower end on, and a constant. -/
structure NF where
  terms : List (Nat × Int × Int)     -- node, lower end, weight
  c : Int
  deriving DecidableEq, Repr, Inhabited

def termsVal (σ : Nat → W) : List (Nat × Int × Int) → Int
  | [] => 0
  | (k, lo, w) :: r => w * dec lo (σ k) + termsVal σ r

def NF.val (σ : Nat → W) (a : NF) : Int := termsVal σ a.terms + a.c

/-- A polynomial expression in such sums. -/
inductive RE where
  | leaf (a : NF)
  | add (a b : RE)
  | mul (a b : RE)
  deriving DecidableEq, Repr, Inhabited

def RE.val (σ : Nat → W) : RE → Int
  | .leaf a => a.val σ
  | .add a b => a.val σ + b.val σ
  | .mul a b => a.val σ * b.val σ

structure St where
  rng : Trie Rng
  rels : List (RE × Rng)
  dvds : List (RE × Int)
  sums : List (NF × Rng)
  vars : List NF

def rngOf (t : Trie Rng) (k : Nat) : Rng := (t.get k).getD Rng.full

def toNF (t : Trie Rng) (at' : List Atom) (rs : Ranges) : Fe → Option NF
  | [] => some ⟨[], 0⟩
  | (j, w) :: r =>
    match toNF t at' rs r with
    | none => none
    | some a =>
      match listAt at' j with
      | none => none
      | some (.c v) => some ⟨a.terms, a.c + w * dec (rs.get j).lo v⟩
      | some (.n k) =>
        if (rs.get j).lo ≤ (rngOf t k).lo ∧ (rngOf t k).hi < (rs.get j).lo + 2 ^ 64 then
          some ⟨(k, (rngOf t k).lo, w) :: a.terms, a.c⟩
        else none

def toNFs (t : Trie Rng) (at' : List Atom) (rs : Ranges) : List Fe → Option (List NF)
  | [] => some []
  | e :: r =>
    match toNF t at' rs e, toNFs t at' rs r with
    | some a, some l => some (a :: l)
    | _, _ => none

def RE.scale (c : Int) (a : RE) : RE := .mul (.leaf ⟨[], c⟩) a

def toRE (t : Trie Rng) (at' : List Atom) (rs : Ranges) : Expr → Option RE
  | .var j => (toNF t at' rs [(j, 1)]).map .leaf
  | .const c => some (.leaf ⟨[], c⟩)
  | .add a b => (toRE t at' rs a).bind fun x => (toRE t at' rs b).map fun y => .add x y
  | .sub a b => (toRE t at' rs a).bind fun x => (toRE t at' rs b).map fun y => .add x (y.scale (-1))
  | .neg a => (toRE t at' rs a).map (·.scale (-1))
  | .smul c a => (toRE t at' rs a).map (·.scale c)
  | .mul a b => (toRE t at' rs a).bind fun x => (toRE t at' rs b).map fun y => .mul x y
  | .sq a => (toRE t at' rs a).map fun x => .mul x x

def addTerm (k : Nat) (lo w : Int) : List (Nat × Int × Int) → List (Nat × Int × Int)
  | [] => [(k, lo, w)]
  | (k', lo', w') :: r => if k = k' ∧ lo = lo' then (k', lo', w' + w) :: r else (k', lo', w') :: addTerm k lo w r

def addTerms (c : Int) : List (Nat × Int × Int) → List (Nat × Int × Int) → List (Nat × Int × Int)
  | [], acc => acc
  | (k, lo, w) :: r, acc => addTerms c r (addTerm k lo (c * w) acc)

/-- `a` less a linear form in the variables. -/
def subLin (vars : List NF) : List (Nat × Int) → NF → Option NF
  | [], a => some a
  | (i, c) :: r, a =>
    match vars[i]? with
    | none => none
    | some b => subLin vars r ⟨addTerms (-c) b.terms a.terms, a.c - c * b.c⟩

def isLin (m : Nat) (vars : List NF) (a : NF) (l : Lin) : Bool :=
  match subLin vars l.terms ⟨addTerms 1 a.terms [], a.c - l.c⟩ with
  | none => false
  | some d => d.c % m == 0 && d.terms.all (·.2.2 % m == 0)

def areLin (m : Nat) (vars : List NF) : List NF → List Lin → Bool
  | [], [] => true
  | a :: r, l :: s => isLin m vars a l && areLin m vars r s
  | _, _ => false

def hull (t : Trie Rng) : List (Nat × Int × Int) → Option (Int × Int)
  | [] => some (0, 0)
  | (k, lo, w) :: r =>
    match hull t r with
    | none => none
    | some (a, b) =>
      if lo = (rngOf t k).lo then
        if 0 ≤ w then some (a + w * lo, b + w * (rngOf t k).hi) else some (a + w * (rngOf t k).hi, b + w * lo)
      else none

def sumOk (s : St) (a : NF) (r : Rng) : Bool :=
  s.sums.any (fun e => e.1 == a && r.lo ≤ e.2.lo && e.2.hi ≤ r.hi) ||
    match hull s.rng a.terms with
    | some (lo, hi) => r.lo ≤ lo + a.c && hi + a.c ≤ r.hi
    | none => false

def RE.const? : RE → Option Int
  | .leaf ⟨[], c⟩ => some c
  | _ => none

def dvdOk (s : St) (a : RE) (d : Int) : Bool :=
  s.dvds.any (fun x => x.1 == a && x.2 % d == 0) || a.const?.any (· % d == 0)

def wordOk (t : Trie Rng) (at' : List Atom) (rs : Ranges) (j : Nat) : Bool :=
  match listAt at' j with
  | none => false
  | some (.c v) => dec (rs.get j).lo v ≤ (rs.get j).hi
  | some (.n k) => (rs.get j).lo ≤ (rngOf t k).lo && (rngOf t k).hi ≤ (rs.get j).hi && (rngOf t k).hi < (rs.get j).lo + 2 ^ 64

/-- The words `at'` meet the side `d`, whose elements are the linear forms `args`. -/
def need (m : Nat) (s : St) (d : Side) (at' : List Atom) (args : List Lin) : Bool :=
  d.words.all (fun e => wordOk s.rng at' d.words e.1) &&
  d.sums.all (fun e => match toNF s.rng at' d.words e.1 with
    | some a => sumOk s a e.2
    | none => false) &&
  d.rels.all (fun e => match toRE s.rng at' d.words e.1 with
    | some a => s.rels.any (fun x => x.1 == a && e.2.lo ≤ x.2.lo && x.2.hi ≤ e.2.hi)
    | none => false) &&
  d.dvds.all (fun e => match toRE s.rng at' d.words e.1 with
    | some a => dvdOk s a e.2
    | none => false) &&
  match toNFs s.rng at' d.words d.elems with
  | some l => areLin m s.vars l args
  | none => false

def learnWords (at' : List Atom) (rs : Ranges) : Ranges → Trie Rng → Trie Rng
  | [], t => t
  | (j, _) :: r, t =>
    match listAt at' j with
    | some (.n k) => learnWords at' rs r (if (t.get k).isNone then t.set k (rs.get j) else t)
    | _ => learnWords at' rs r t

def learnSums (t : Trie Rng) (at' : List Atom) (rs : Ranges) : List (Fe × Rng) → List (NF × Rng)
  | [] => []
  | (e, r) :: l =>
    match toNF t at' rs e with
    | some a => (a, r) :: learnSums t at' rs l
    | none => learnSums t at' rs l

def learnRels (t : Trie Rng) (at' : List Atom) (rs : Ranges) : List (Expr × Rng) → List (RE × Rng)
  | [] => []
  | (e, r) :: l =>
    match toRE t at' rs e with
    | some a => (a, r) :: learnRels t at' rs l
    | none => learnRels t at' rs l

def learnDvds (t : Trie Rng) (at' : List Atom) (rs : Ranges) : List (Expr × Int) → List (RE × Int)
  | [] => []
  | (e, r) :: l =>
    match toRE t at' rs e with
    | some a => (a, r) :: learnDvds t at' rs l
    | none => learnDvds t at' rs l

/-- The words `at'` are known to meet the side `d`; its elements become variables. -/
def learn (s : St) (d : Side) (at' : List Atom) : Option St :=
  let t := learnWords at' d.words d.words s.rng
  match toNFs t at' d.words d.elems with
  | some l => some ⟨t, learnRels t at' d.words d.rels ++ s.rels, learnDvds t at' d.words d.dvds ++ s.dvds, learnSums t at' d.words d.sums ++ s.sums, s.vars ++ l⟩
  | none => none

def run (m : Nat) (sides : List (Side × Side)) : List Step → St → Option St
  | [], s => some s
  | x :: r, s =>
    match sides[x.f.id]? with
    | none => none
    | some (i, o) =>
      if need m s i x.ins x.f.args && x.f.base == s.vars.length && x.f.n == o.elems.length then
        match learn s o x.outs with
        | some s => run m sides r s
        | none => none
      else none

def check (m : Nat) (sides : List (Side × Side)) (i o : Side) (ins outs : List Atom) (steps : List Step)
    (res : List Lin) : Bool :=
  match learn ⟨Trie.empty, [], [], [], []⟩ i ins with
  | none => false
  | some s =>
    match run m sides steps s with
    | none => false
    | some s => need m s o outs res

/-! ## The calls of a word function as stages -/

def exprBelow (n : Nat) : Expr → Bool
  | .var i => i % vbase < n
  | .const _ => true
  | .add a b | .sub a b | .mul a b => exprBelow n a && exprBelow n b
  | .neg a | .smul _ a | .sq a => exprBelow n a

/-- The side speaks of the first `n` words only. -/
def sideBelow (n : Nat) (d : Side) : Bool :=
  d.words.all (·.1 % vbase < n) && d.sums.all (·.1.all (·.1 % vbase < n)) && d.elems.all (·.all (·.1 % vbase < n)) &&
    d.rels.all (exprBelow n ·.1) && d.dvds.all (exprBelow n ·.1)

/-- The calls in a body, paired with the given steps; `lens` are the numbers of results of the functions. -/
def appSteps (lens : List Nat) : Nat → List Stmt → List FStep → Option (List Step)
  | _, [], [] => some []
  | _, [], _ :: _ => none
  | i, .app f args k :: r, fs =>
    match fs with
    | [] => none
    | x :: fs =>
      if x.id = f ∧ lens.getD f 0 = k then
        (appSteps lens (i + k) r fs).map (⟨x, args, (List.range k).map fun j => .n (i + j)⟩ :: ·)
      else none
  | i, s :: r, fs => appSteps lens (i + s.width) r fs

def sidesBelow : List (Side × Side) → List Nat → Bool
  | [], _ => true
  | d :: r, l => sideBelow (l.headD 0) d.2 && sidesBelow r l.tail

/-- The calls of `g` are the steps `fs`, and its results are `res`. -/
def checkFn (m : Nat) (sides : List (Side × Side)) (lens : List Nat) (i o : Side) (g : Fn) (fs : List FStep)
    (res : List Lin) : Bool :=
  wfBody g.nIn g.body && sideBelow g.nIn i && sidesBelow sides lens &&
    match appSteps lens g.nIn g.body fs with
    | some steps => check m sides i o ((List.range g.nIn).map .n) g.outs steps res
    | none => false

end NistP.Arith.Net
