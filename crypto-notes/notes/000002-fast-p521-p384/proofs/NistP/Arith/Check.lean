import NistP.Arith.Poly
/-!
# The arithmetic checker

The checker replays a certificate (a list of commands) along the body of a word function.  It knows
* *atoms*: integer unknowns with ranges, each defined by a floor division or as the integer a word stands for;
* *facts*: polynomials in the atoms with a range; a fact with range `[0,0]` is a zero;
* for a node, a fact whose value is congruent to the word modulo 2^64;
* *multiples*: polynomials known to be divisible by the modulus;
* for a variable of the specification's program, a polynomial congruent to it.
-/
namespace NistP.Arith
open Isa

structure Fact where
  p : Poly
  r : Rng
  deriving Repr, Inhabited

/-- How an atom is defined. -/
inductive Def where
  | div (p : Poly) (k : Nat)      -- floor (p / 2^k)
  | quot (p : Poly) (d : Int)     -- floor (p / d)
  | rne (p : Poly) (k : Nat)      -- p / 2^k rounded to the nearest integer, ties to even
  | wide (n k : Nat)              -- node n as a double, in units of the grid k
  | word (lo : Int) (n : Nat)     -- the integer in [lo, lo + 2^64) congruent to node n
  deriving Repr, Inhabited

/-- The last call: first result node, number of results, specification, arguments. -/
structure Call where
  base : Nat
  nOut : Nat
  spec : Spec
  args : List Atom
  deriving Repr, Inhabited

structure St where
  nA : Nat := 1                 -- next atom
  atoms : Trie Rng := .leaf
  nF : Nat := 0                 -- next fact
  facts : Trie Fact := .leaf
  rep : Trie Nat := .leaf       -- node ↦ fact
  nM : Nat := 0
  mults : Trie Poly := .leaf
  cur : Nat                     -- node defined by the next statement
  body : List Stmt
  last : Option Call := none
  nV : Nat                      -- variable defined by the next line
  lines : List Expr
  fe : Trie Poly := .leaf
  wide : Trie (Nat × Nat) := .leaf   -- node ↦ grid, fact: a double whose integer is large
  guess : List (Nat × Rng) := []     -- ranges of nodes that are assumed
  deriving Inhabited

/-- What is fixed during a run. -/
structure Ctx where
  spec : Spec
  nIn : Nat
  calls : List (Nat × Spec)
  deriving Inhabited

abbrev Lin := List (Int × Nat)       -- coefficient, fact
abbrev Cof := List (Poly × Nat)      -- cofactor, zero fact (or multiple)

/-- A slice `M` of a word `A`: facts `L` (the bits below) and `M`. -/
structure Piece where
  l : Nat
  m : Nat
  deriving Repr, Inhabited, DecidableEq

inductive Cmd where
  -- new facts
  | input (i : Nat)                          -- atom for input word i; fact; binds node i
  | inSum (k : Nat)                          -- fact for the k-th assumed sum
  | inRel (k : Nat)                          -- fact for the k-th assumed relation
  | inDvd (k i : Nat)                        -- d divides F_i by assumption k: atom q; facts q and the zero F_i - d q
  | inMult (k : Nat)                         -- new multiple from the k-th assumed divisibility
  | multComb (z mz : Cof)                    -- new multiple: a combination of zeros and multiples
  | havoc (n : Nat) (lo : Int)               -- atom for node n in [lo, lo + 2^64); fact; binds the node
  | lin (c0 : Int) (l : Lin) (mono : Bool)
  | mul (i j : Nat)
  | split (i k : Nat)                        -- atom h; facts h and F_i - 2^k h
  | div (i : Nat) (d : Int)                  -- F_i / d, all coefficients divisible
  | atomise (i : Nat)                        -- atom a; facts a and the zero F_i - a
  | boolSq (i : Nat)                         -- the zero F_i^2 - F_i for F_i in [0,1]
  | reexp (i : Nat) (z : Cof)                -- F_i + sum of cofactor * zero, same range
  -- better ranges, in place
  | refine (i : Nat) (k : Int) (l : Lin)     -- k F_i + sum c F is bounded monomial by monomial
  | refineCases (i : Nat) (atoms : List Nat) (hints : List (List (Int × Lin)))
  | cong (i : Nat) (d r : Int)               -- F_i - r has coefficients divisible by d
  | tighten (a i : Nat)                      -- F_i is the atom a
  | renode (n j : Nat) (z : Cof)
  | assume (k : Nat)                         -- the k-th assumed range holds of the fact of its node
  | prune (facts nodes atoms mults vars : List Nat)   -- forgets all but these
  -- statements
  | skip (n : Nat)                           -- n statements without assumptions
  | raw (c : Nat)                            -- add sub mul shl-by-constant; adc sbb (c: low bit of the carry)
  | alias (i : Nat) (c : Nat)                -- as raw, but binds the node to F_i, congruent to the result
  | prodHi (a b l h : Nat)                   -- umulh smulh mul52hi: A B = L + 2^w H; binds to H
  | prodLo (a b l : Nat)                     -- mul52lo: A B = L mod 2^52; mul32u mul32s: A B = L mod 2^64; binds to L
  | carry (a b c l h : Nat)                  -- carry: A+B+C = L + 2^w H; borrow, ltu: A-B-C = L - 2^w H; lts; binds to H
  | sar (a l h : Nat)                        -- A = L + 2^k H
  | sext (a : Nat)                           -- binds to the signed view
  | cat (ps : List Piece) (rawTop : Bool)    -- cat, ext, shifts by constants, and with a run of ones; new fact
  | disj (k a : Nat)                         -- or, xor: first in [0,2^k), second divisible by 2^k (either order); new fact
  | cases (atoms : List Nat) (r : Poly)      -- new fact
  | bool                                     -- atom in [0,1]; new fact
  | andLe (a : Nat)                          -- and: atom in [0, A], A the unsigned view of the first or second operand
  | nonzero                                  -- eqz of a word whose range excludes 0; new fact 0
  | assert
  | app (which : Nat) (sums : List Nat)      -- which: position in the list of specifications
  | appWord (j : Nat)                        -- atom for result j of the last call; fact; binds the node
  | appSum (k : Nat)
  | appRel (k : Nat)
  | appDvd (k i : Nat)
  | appMult (k : Nat)
  | appElem (k : Nat)                        -- new multiple
  -- doubles (grids ka kb kc of the operands, kr of the result; m: unit of the exact value)
  | fexact (ka kb kc kr m l : Nat)           -- the exact result F_l fits 53 bits
  | fround (ka kb kc kr u m i : Nat)         -- F_i exact, in u + 1 known binades: atom R; facts R and F_i - 2^j R
  | fnear (ka kb kc kr m t i h p a b l : Nat) -- 2^t F_i exact, rounded to F_l = 2 F_h + F_p - F_(l+1) (remainders F_a, F_b); fact of the error
  | fwide (ka kb kc kr u i : Nat)            -- F_i exact, of up to 53 + u bits: atom T; facts T and F_i - T
  | fok (ka kb kc kr u i : Nat)              -- only zeros and normal doubles occur; new fact
  | freduce (k : Nat)                        -- atom Q; facts Q and the rest
  | fview (n k k' i : Nat) (z : Cof)         -- F_i is the view of node n on another grid
  | fbits (n k : Nat)                        -- new fact for the bits of a double in a known binade
  | fint (n k i : Nat)                       -- the converse: F_i is the view
  | fcases (n k : Nat) (atoms : List Nat) (r : Poly) (srcs : List (Atom × Bool))  -- new fact
  | xorTop                                   -- new fact
  -- the program of the specification
  | feIn (j : Nat)
  | line
  | skipLine
  | cut (j : Nat) (g : Poly) (l : Lin) (z mz : Cof)
  deriving Repr, Inhabited

/-- Hints for the end: facts for the promised sums (then relations), cofactors for the promised elements. -/
structure Final where
  sums : List Nat
  elems : List (Cof × Cof)
  deriving Repr, Inhabited

def exprPoly (m : Int) (get : Nat → Option Poly) : Expr → Option Poly
  | .var i => get i
  | .const c => some (.const c)
  | .add a b => (exprPoly m get a).bind fun p => (exprPoly m get b).map fun q => p.add q
  | .sub a b => (exprPoly m get a).bind fun p => (exprPoly m get b).map fun q => p.sub q
  | .neg a => (exprPoly m get a).map (·.scale (-1))
  | .smul c a => (exprPoly m get a).map fun p => (p.scale c).reduce m
  | .mul a b => (exprPoly m get a).bind fun p => (exprPoly m get b).map fun q => (p.mul q).reduce m
  | .sq a => (exprPoly m get a).map fun p => (p.mul p).reduce m

namespace St

def push (s : St) (f : Fact) : St := { s with nF := s.nF + 1, facts := s.facts.set f s.nF }
def bind (s : St) (n i : Nat) : St := { s with rep := s.rep.set i n }
/-- Leaves the next statement (which defines one node), binding its node to fact `i`. -/
def next (s : St) (rest : List Stmt) (i : Nat) : St :=
  { s with rep := s.rep.set i s.cur, cur := s.cur + 1, body := rest }
def nextNew (s : St) (rest : List Stmt) (f : Fact) : St := (s.push f).next rest s.nF
def newAtom (s : St) (r : Rng) : St := { s with atoms := s.atoms.set r s.nA }

def constFact (c : Int) : Fact := ⟨.const c, .pt c⟩

/-- A fact congruent to the word modulo 2^64. -/
def ofAtom (s : St) : Atom → Option Fact
  | .c v => some (constFact v.toNat)
  | .n n => (s.rep.get n).bind s.facts.get

/-- Fact `i`, if it is congruent to node `n` modulo `2^w`. -/
def congView (s : St) (n w i : Nat) : Option Fact :=
  match s.rep.get n, s.facts.get i with
  | some j, some f =>
    if i = j then some f else
    match s.facts.get j with
    | some g => if (f.p.sub g.p).allDvd (pow2 w) then some f else none
    | none => none
  | _, _ => none

/-- A fact equal to the low `w ≤ 64` bits of the word. -/
def viewU (s : St) (a : Atom) (w i : Nat) : Option Fact :=
  match a with
  | .c v => some (constFact (v.toNat % 2 ^ w : Nat))
  | .n n => (s.congView n w i).bind fun f => if w ≤ 64 && f.r.within 0 (pow2 w - 1) then some f else none

/-- A fact equal to the low `w` bits of the word read as a signed number. -/
def viewS (s : St) (a : Atom) (w i : Nat) : Option Fact :=
  match a with
  | .c v => some (constFact (W.sval v w))
  | .n n => (s.congView n w i).bind fun f =>
      if w ≤ 64 && -(pow2 w) ≤ 2 * f.r.lo && 2 * f.r.hi < pow2 w then some f else none

/-- A fact equal to `dec lo` of the word. -/
def viewD (s : St) (a : Atom) (lo : Int) : Option Fact :=
  match a with
  | .c v => some (constFact (dec lo v))
  | .n _ => (s.ofAtom a).bind fun f => if f.r.within lo (lo + (pow2 64 - 1)) then some f else none

def lin (s : St) : Lin → Fact → Option Fact
  | [], acc => some acc
  | (c, i) :: r, acc => (s.facts.get i).bind fun f => lin s r ⟨acc.p.addMul c f.p, acc.r.add (f.r.scale c)⟩

/-- Adds multiples of zero facts. -/
def addZeros (s : St) : Cof → Poly → Option Poly
  | [], acc => some acc
  | (c, i) :: r, acc => (s.facts.get i).bind fun f =>
      if f.r.within 0 0 then addZeros s r (acc.add (f.p.mul c)) else none

def addMults (s : St) : Cof → Poly → Option Poly
  | [], acc => some acc
  | (c, i) :: r, acc => (s.mults.get i).bind fun p => addMults s r (acc.add (p.mul c))

/-- The weighted sum of the integers that the words `at' i` stand for. -/
def feOf (s : St) (rs : Ranges) (at' : Nat → Option Atom) : Fe → Option Poly
  | [] => some .nil
  | (i, c) :: r =>
    match (at' i).bind (s.viewD · (rs.get i).lo), feOf s rs at' r with
    | some f, some p => some (p.addMul c f.p)
    | _, _ => none

def fesOf (s : St) (rs : Ranges) (at' : Nat → Option Atom) : List Fe → Option (List Poly)
  | [] => some []
  | e :: r =>
    match s.feOf rs at' e, fesOf s rs at' r with
    | some p, some ps => some (p :: ps)
    | _, _ => none

def wordsOk (s : St) (rs : Ranges) (at' : Nat → Option Atom) : Ranges → Bool
  | [] => true
  | e :: r =>
    (match (at' e.1).bind (s.viewD · (rs.get e.1).lo) with
     | some f => decide (f.r.hi ≤ (rs.get e.1).hi)
     | none => false) && wordsOk s rs at' r

def sumsOk (s : St) (rs : Ranges) (at' : Nat → Option Atom) : List (Fe × Rng) → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | e :: r, i :: is =>
    (match s.feOf rs at' e.1, s.facts.get i with
     | some p, some f => (p.sub f.p).allDvd 0 && f.r.within e.2.lo e.2.hi
     | _, _ => false) && sumsOk s rs at' r is

def relOf (s : St) (rs : Ranges) (at' : Nat → Option Atom) (e : Expr) : Option Poly :=
  exprPoly 0 (fun i => ((at' i).bind (s.viewD · (rs.get i).lo)).map (·.p)) e

def relsOk (s : St) (rs : Ranges) (at' : Nat → Option Atom) : List (Expr × Rng) → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | e :: r, i :: is =>
    (match s.relOf rs at' e.1, s.facts.get i with
     | some p, some f => (p.sub f.p).allDvd 0 && f.r.within e.2.lo e.2.hi
     | _, _ => false) && relsOk s rs at' r is

/-- Hints come in pairs `j t`: a zero fact `j - 1` and a multiple `t - 1` to subtract (0: none). -/
def dvdsOk (s : St) (m : Int) (rs : Ranges) (at' : Nat → Option Atom) : List (Expr × Int) → List Nat → Bool
  | [], _ => true
  | e :: r, j :: t :: is =>
    (match (s.relOf rs at' e.1).bind (s.addZeros (if j = 0 then [] else [(.const (-1), j - 1)])) with
     | some p =>
       if t = 0 then p.allDvd e.2 else
       match s.mults.get (t - 1) with
       | some q => m % e.2 == 0 && (p.sub q).allDvd e.2
       | none => false
     | none => false) && dvdsOk s m rs at' r is
  | _, _ => false

/-- The words are in the ranges of the side; `hints` names a fact for each sum, then one for each relation,
then a pair for each divisibility. -/
def sideOk (s : St) (m : Int) (d : Side) (at' : Nat → Option Atom) (hints : List Nat) : Bool :=
  s.wordsOk d.words at' d.words && s.sumsOk d.words at' d.sums hints &&
    s.relsOk d.words at' d.rels (hints.drop d.sums.length) &&
    s.dvdsOk m d.words at' d.dvds (hints.drop (d.sums.length + d.rels.length))

def pushMult (s : St) (p : Poly) : St := { s with nM := s.nM + 1, mults := s.mults.set p s.nM }

/-- The multiple that a divisibility of a side gives. -/
def dvdMult (s : St) (m : Int) (d : Side) (at' : Nat → Option Atom) (k : Nat) : Option St :=
  (d.dvds[k]?).bind fun e => (s.relOf d.words at' e.1).bind fun p =>
    if e.2 % m = 0 then some (s.pushMult p) else none

/-- The quotient that a divisibility of a side gives. -/
def dvdAtom (s : St) (d : Side) (at' : Nat → Option Atom) (k i : Nat) : Option (St × Def) :=
  (d.dvds[k]?).bind fun e => (s.relOf d.words at' e.1).bind fun p => (s.facts.get i).bind fun f =>
    if 0 < e.2 && (p.sub f.p).allDvd 0 then
      some (((s.newAtom (f.r.exactDiv e.2)).push ⟨.var s.nA, f.r.exactDiv e.2⟩).push
        ⟨f.p.addMul (-e.2) (.var s.nA), .pt 0⟩, .quot f.p e.2)
    else none

/-- Range of `F` from a bound on `k F + sum`, under an assignment of atoms. -/
def refineAt (s : St) (f : Fact) (k : Int) (l : Lin) (asg : List (Nat × Int)) : Option Rng :=
  if 0 < k then
    (s.lin l ⟨.nil, .pt 0⟩).bind fun e =>
      (((e.p.addMul k f.p).subst asg).range s.atoms).map fun r => f.r.meet ((r.sub e.r).exactDiv k)
  else none

/-- The intersection of several such ranges. -/
def refineAll (s : St) (f : Fact) (asg : List (Nat × Int)) : List (Int × Lin) → Option Rng
  | [] => some f.r
  | h :: r =>
    match s.refineAt f h.1 h.2 asg, refineAll s f asg r with
    | some a, some b => some (a.meet b)
    | _, _ => none

end St

/-- The hull of `k t` for `t = t0 .. t0 + n - 1`. -/
def hullFor (k : Nat → Option Rng) : Nat → Nat → Option Rng
  | 0, _ => some .empty
  | n + 1, t =>
    match k t, hullFor k n (t + 1) with
    | some a, some b => some (a.join b)
    | _, _ => none

/-- The hull of `k` over all assignments of the atoms within their ranges; cases are numbered in
mixed radix, the first atom most significant. -/
def enum (at' : Trie Rng) (k : Nat → List (Nat × Int) → Option Rng) :
    List Nat → Nat → List (Nat × Int) → Option Rng
  | [], idx, asg => k idx asg
  | a :: r, idx, asg =>
    (at'.get a).bind fun g =>
      let n := (g.hi - g.lo + 1).toNat
      if n ≤ 4096 then hullFor (fun t => enum at' k r (idx * n + t) ((a, g.lo + t) :: asg)) n 0 else none

def ternB (imm : Nat) (x y z : Bool) : Bool := imm.testBit (4 * x.toNat + 2 * y.toNat + z.toNat)

/-- The values a bit of the operand can have. -/
def bitsOf (f : Fact) : List Bool :=
  match f.p.isConst with
  | some c => if c % pow2 64 = 0 then [false] else if c % pow2 64 = pow2 64 - 1 then [true] else [false, true]
  | none => [false, true]

def ternIs (imm : Nat) (a b c : Fact) (g : Bool → Bool → Bool → Bool) : Bool :=
  (bitsOf a).all fun x => (bitsOf b).all fun y => (bitsOf c).all fun z => ternB imm x y z == g x y z

def notFact (f : Fact) : Fact := ⟨(Poly.const (-1)).sub f.p, (Rng.pt (-1)).sub f.r⟩

/-- `xor` (0), `and` (1), `or` (2) of a value with a constant that covers it or lies above it. -/
def lowConst (kind : Nat) (x k : Fact) : Option Fact :=
  k.p.isConst.bind fun v =>
    let c := (v % pow2 64).toNat
    if kind ≤ 1 && c + 1 = 2 ^ (c + 1).log2 && x.r.within 0 c then
      some (if kind = 0 then ⟨(Poly.const c).sub x.p, (Rng.pt c).sub x.r⟩ else x)
    else if kind ≠ 1 && tzAux 64 c ≤ 64 && c % 2 ^ tzAux 64 c = 0 && x.r.within 0 (pow2 (tzAux 64 c) - 1) then
      some ⟨x.p.add (.const c), x.r.add (.pt c)⟩
    else none

def binConst (kind : Nat) (x y : Fact) : Option Fact := (lowConst kind x y).orElse fun _ => lowConst kind y x

def ternPair (imm : Nat) (a b c : Fact) : Option Fact :=
  if ternIs imm a b c (fun x y _ => x ^^ y) then binConst 0 a b
  else if ternIs imm a b c (fun x _ z => x ^^ z) then binConst 0 a c
  else if ternIs imm a b c (fun _ y z => y ^^ z) then binConst 0 b c
  else if ternIs imm a b c (fun x y _ => x && y) then binConst 1 a b
  else if ternIs imm a b c (fun x _ z => x && z) then binConst 1 a c
  else if ternIs imm a b c (fun _ y z => y && z) then binConst 1 b c
  else if ternIs imm a b c (fun x y _ => x || y) then binConst 2 a b
  else if ternIs imm a b c (fun x _ z => x || z) then binConst 2 a c
  else if ternIs imm a b c (fun _ y z => y || z) then binConst 2 b c
  else none

def ternBase (imm : Nat) (a b c : Fact) : Option Fact :=
  if ternIs imm a b c (fun _ _ _ => false) then some (St.constFact 0)
  else if ternIs imm a b c (fun _ _ _ => true) then some (St.constFact (-1))
  else if ternIs imm a b c (fun x _ _ => x) then some a
  else if ternIs imm a b c (fun _ y _ => y) then some b
  else if ternIs imm a b c (fun _ _ z => z) then some c
  else if ternIs imm a b c (fun x _ _ => !x) then some (notFact a)
  else if ternIs imm a b c (fun _ y _ => !y) then some (notFact b)
  else if ternIs imm a b c (fun _ _ z => !z) then some (notFact c)
  else ternPair imm a b c

/-- The result of an operation whose operands are constants or pass through. -/
def opBase (o : Op) (a b c : Fact) : Option Fact :=
  match a.p.isConst, b.p.isConst, c.p.isConst with
  | some x, some y, some z =>
    some (St.constFact (o.eval (BitVec.ofInt 64 x) (BitVec.ofInt 64 y) (BitVec.ofInt 64 z)).toNat)
  | x, y, _ =>
    match o with
    | .and => ternBase 0xC0 a b (St.constFact 0)
    | .or => ternBase 0xFC a b (St.constFact 0)
    | .xor => ternBase 0x3C a b (St.constFact 0)
    | .tern i => ternBase i a b c
    | .mux => x.map fun v => if v % pow2 64 = 0 then c else b
    | .shl => y.bind fun v =>
        if 0 ≤ v && v < 64 then some ⟨a.p.scale (pow2 v.toNat), a.r.scale (pow2 v.toNat)⟩ else none
    | _ => none

def Fact.subst (asg : List (Nat × Int)) (f : Fact) : Fact :=
  let p := f.p.subst asg
  match p.isConst with
  | some c => ⟨p, .pt c⟩
  | none => ⟨p, f.r⟩

/-- A concatenation of slices of words that are constant under the assignment. -/
def St.catConst (s : St) (asg : List (Nat × Int)) : List Slice → Option Nat
  | [] => some 0
  | sl :: r => (s.ofAtom sl.src).bind fun f => (f.p.subst asg).isConst.bind fun v => (St.catConst s asg r).map fun t =>
      ((v % pow2 64).toNat >>> sl.lo) % 2 ^ sl.len + 2 ^ sl.len * t

/-- The result of a statement under an assignment of atoms. -/
def St.stmtBase (s : St) (asg : List (Nat × Int)) : Stmt → Option Fact
  | .op o a b c =>
    match s.ofAtom a, s.ofAtom b, s.ofAtom c with
    | some x, some y, some z => opBase o (x.subst asg) (y.subst asg) (z.subst asg)
    | _, _, _ => none
  | .sel x alts =>
    (s.ofAtom x).bind fun f => (f.p.subst asg).isConst.bind fun v =>
      (s.ofAtom (alts.getD (v % pow2 64).toNat (.c 0))).map (·.subst asg)
  | .cat l => (s.catConst asg l).map fun v => St.constFact (v : Nat)
  | _ => none

/-- Under the assignment, `r` is the result up to a constant multiple of 2^64; its range then. -/
def St.caseAt (s : St) (st : Stmt) (r : Poly) (asg : List (Nat × Int)) : Option Rng :=
  (s.stmtBase asg st).bind fun f => ((r.subst asg).sub f.p).isConst.bind fun d =>
    if d % pow2 64 = 0 then some (f.r.add (.pt d)) else none

/-- The result of a ring operation on the facts of the operands. -/
def St.rawOp (s : St) (o : Op) (a b c : Atom) (h : Nat) : Option Fact :=
  match s.ofAtom a, s.ofAtom b with
  | some x, some y =>
    match o with
    | .add => some ⟨x.p.add y.p, x.r.add y.r⟩
    | .sub => some ⟨x.p.sub y.p, x.r.sub y.r⟩
    | .mul => some ⟨x.p.mul y.p, x.r.mul y.r⟩
    | .adc => (s.viewU c 1 h).map fun z => ⟨(x.p.add y.p).add z.p, (x.r.add y.r).add z.r⟩
    | .sbb => (s.viewU c 1 h).map fun z => ⟨(x.p.sub y.p).sub z.p, (x.r.sub y.r).sub z.r⟩
    | .shl => match b with
      | .c v => if v.toNat < 64 then some ⟨x.p.scale (pow2 v.toNat), x.r.scale (pow2 v.toNat)⟩ else none
      | _ => none
    | _ => none
  | _, _ => none

/-- `x = L + sign * 2^w * H` with `L` in `[0, 2^w)`. -/
def St.isSplit (s : St) (x : Poly) (w : Nat) (sign : Int) (l h : Nat) : Bool :=
  match s.facts.get l, s.facts.get h with
  | some fl, some fh => fl.r.within 0 (pow2 w - 1) && ((x.sub fl.p).addMul (-(sign * pow2 w)) fh.p).allDvd 0
  | _, _ => false

/-- A fact for the slice; equal to it, or, if `raw`, congruent to it modulo `2^len`. -/
def St.slice (s : St) (sl : Slice) (pc : Piece) (raw : Bool) : Option Fact :=
  match sl.src with
  | .c v => some (St.constFact ((v.toNat >>> sl.lo) % 2 ^ sl.len : Nat))
  | .n n =>
    match s.ofAtom (.n n), (if sl.lo = 0 then some (St.constFact 0) else s.facts.get pc.l), s.facts.get pc.m with
    | some x, some fl, some fm =>
      if sl.lo + sl.len ≤ 64 && fl.r.within 0 (pow2 sl.lo - 1) && (raw || fm.r.within 0 (pow2 sl.len - 1)) &&
        ((x.p.sub fl.p).addMul (-(pow2 sl.lo)) fm.p).allDvd (pow2 (sl.lo + sl.len)) then some fm else none
    | _, _, _ => none

/-- The concatenation from bit `pos` on; a slice that reaches bit 64 may be taken raw. -/
def St.cat (s : St) (rawTop : Bool) : List Slice → List Piece → Nat → Option Fact
  | [], _, _ => some (St.constFact 0)
  | sl :: r, ps, pos =>
    match s.slice sl (ps.headD ⟨0, 0⟩) (rawTop && 64 ≤ pos + sl.len), St.cat s rawTop r ps.tail (pos + sl.len) with
    | some f, some g => some ⟨g.p.addMul (pow2 pos) f.p, g.r.add (f.r.scale (pow2 pos))⟩
    | _, _ => none

/-- `and` with the ones at bits `lo .. lo+len-1`. -/
def maskSlices (a : Atom) (v : W) : Option (List Slice) :=
  let lo := tzAux 64 v.toNat
  let len := (v.toNat >>> lo + 1).log2
  if lo + len ≤ 64 && v.toNat = (2 ^ len - 1) * 2 ^ lo then some [⟨.c 0, 0, lo⟩, ⟨a, lo, len⟩] else none

/-- The statement as a concatenation of slices. -/
def asCat : Stmt → Option (List Slice)
  | .cat l => some l
  | .op (.ext lo len) a _ _ => some [⟨a, lo, len⟩]
  | .op .shr a (.c v) _ => if v.toNat < 64 then some [⟨a, v.toNat, 64 - v.toNat⟩] else none
  | .op .shl a (.c v) _ => if v.toNat < 64 then some [⟨.c 0, 0, v.toNat⟩, ⟨a, 0, 64 - v.toNat⟩] else none
  | .op .and a (.c v) _ => maskSlices a v
  | .op .and (.c v) a _ => maskSlices a v
  | _ => none

def skipStmts : Nat → Nat → List Stmt → Option (Nat × List Stmt)
  | 0, cur, l => some (cur, l)
  | n + 1, cur, .op .. :: r => skipStmts n (cur + 1) r
  | n + 1, cur, .cat _ :: r => skipStmts n (cur + 1) r
  | n + 1, cur, .sel .. :: r => skipStmts n (cur + 1) r
  | _ + 1, _, _ => none

def isBoolOp : Op → Bool
  | .carry _ | .borrow _ | .ovfAdd _ | .ovfSub _ | .eqz | .ltu | .lts => true
  | _ => false

def linesPoly (m : Int) : List Expr → List Poly → Option (List Poly)
  | [], env => some env
  | e :: r, env => (exprPoly m (fun i => env[i]?) e).bind fun p => linesPoly m r (env ++ [p])

def inAt (nIn i : Nat) : Option Atom := if i % vbase < nIn then some (.n i) else none
def outAt (c : Call) (j : Nat) : Option Atom :=
  if j % vbase < c.nOut && c.base + c.nOut ≤ vbase then some (.n (c.base + j)) else none

/-- The upper end of the range of word `i` of a side that is in range. -/
def wordRng (rs : Ranges) (i : Nat) : Rng :=
  ⟨(rs.get i).lo, min (rs.get i).hi ((rs.get i).lo + (pow2 64 - 1))⟩

def St.disj (s : St) (rest : List Stmt) (x y : Atom) (k a : Nat) : Option St :=
  match s.viewU x 64 a, s.ofAtom y with
  | some f, some g =>
    if k ≤ 64 && f.r.within 0 (pow2 k - 1) && g.p.allDvd (pow2 k) then
      some (s.nextNew rest ⟨f.p.add g.p, f.r.add g.r⟩) else none
  | _, _ => none

/-! ### Doubles

The integer that node `n` stands for as a double on the grid `k` is the word of the virtual node `vnode k n`. -/

def St.viewN (s : St) (n k : Nat) : Option Fact :=
  (s.ofAtom (.n (vnode k n))).bind fun f => if f.r.within (1 - pow2 62) (pow2 62 - 1) then some f else none

/-- A fact equal to the integer that the word stands for as a double on the grid `k`. -/
def St.viewF (s : St) (a : Atom) (k : Nat) : Option Fact :=
  match a with
  | .c v => if F64.expo v ≠ 2047 && F64.val v % pow2 k == 0 then some (St.constFact (F64.val v / pow2 k)) else none
  | .n n => if n < vbase then
      match s.wide.get n with
      | some (g, i) => if g = k then s.facts.get i else s.viewN n k
      | none => s.viewN n k
    else none

/-- The exact value of a fused operation in units of `2^(m - 2148)`. -/
def St.fmaPoly (s : St) (np nc : Bool) (a b c : Atom) (ka kb kc m : Nat) : Option Poly :=
  match s.viewF a ka, s.viewF b kb, s.viewF c kc with
  | some x, some y, some z =>
    if m ≤ ka + kb && m ≤ kc + 1074 then
      some (((x.p.mul y.p).scale (if np then -pow2 (ka + kb - m) else pow2 (ka + kb - m))).addMul
        (if nc then -pow2 (kc + 1074 - m) else pow2 (kc + 1074 - m)) z.p) else none
  | _, _, _ => none

/-- Leaves the next statement, binding the view of its node on the grid `k` to fact `i`. -/
def St.nextF (s : St) (rest : List Stmt) (k i : Nat) : St :=
  { s with rep := s.rep.set i (vnode k s.cur), cur := s.cur + 1, body := rest }

def St.fexact (s : St) (ka kb kc kr m l : Nat) : Option St :=
  match s.body, s.facts.get l with
  | .op (.fma np nc) a b c :: rest, some f => (s.fmaPoly np nc a b c ka kb kc m).bind fun p =>
      if m ≤ kr + 1074 && kr ≤ 2040 && s.cur < vbase && f.r.within (-pow2 53) (pow2 53) &&
        (p.addMul (-pow2 (kr + 1074 - m)) f.p).allDvd 0 then some (s.nextF rest kr l) else none
  | _, _ => none

/-- Range of `q` if `x - 2^j q` is at most `e` in size. -/
def Rng.near (x : Rng) (j : Nat) (e : Int) : Rng := (x.add ⟨-e, e⟩).exactDiv (pow2 j)

def St.fround (s : St) (ka kb kc kr u m i : Nat) : Option (St × Def) :=
  match s.body, s.facts.get i with
  | .op (.fma np nc) a b c :: rest, some f => (s.fmaPoly np nc a b c ka kb kc m).bind fun p =>
      let j := kr + 1074 - m
      let e := pow2 (j + u) / 2
      let r := f.r.near j e
      if m ≤ kr + 1074 && kr + u ≤ 2040 && u ≤ 8 && s.cur < vbase && (p.sub f.p).allDvd 0 &&
        (f.r.within (pow2 (52 + j)) (pow2 (53 + u + j) - 1) || f.r.within (1 - pow2 (53 + u + j)) (-pow2 (52 + j))) &&
        r.within (1 - pow2 62) (pow2 62 - 1) then
        some (((((s.newAtom r).push ⟨.var s.nA, r⟩).push ⟨f.p.addMul (-pow2 j) (.var s.nA), ⟨-e, e⟩⟩).nextF rest kr s.nF),
          .word r.lo (vnode kr s.cur)) else none
  | _, _ => none

/-- Rounding in one binade, to a value that two divisions determine: equal values are rounded alike. -/
def St.fnear (s : St) (ka kb kc kr m t i h p a b l : Nat) : Option St :=
  match s.body, s.facts.get i, s.facts.get h, s.facts.get p, s.facts.get a, s.facts.get b, s.facts.get l, s.facts.get (l + 1) with
  | .op (.fma np nc) x y z :: rest, some f, some h, some p, some a, some b, some r, some o =>
    (s.fmaPoly np nc x y z ka kb kc m).bind fun v =>
      let j := kr + 1073 - m - t
      let base := f.p.addMul (-4 * pow2 j) h.p
      if m + t ≤ kr + 1073 && kr ≤ 2040 && s.cur < vbase && (v.addMul (-pow2 t) f.p).allDvd 0 &&
        (f.r.within (pow2 (53 + j)) (pow2 (54 + j) - 1) || f.r.within (1 - pow2 (54 + j)) (-pow2 (53 + j))) &&
        ((base.add (.const (pow2 j))).sub a.p).allDvd 0 && a.r.within 0 (4 * pow2 j - 1) &&
        (((base.addMul (-4 * pow2 j) p.p).add (.const (3 * pow2 j - 1))).sub b.p).allDvd 0 && b.r.within 0 (4 * pow2 j - 1) &&
        (((p.p.addMul 2 h.p).sub r.p).sub o.p).allDvd 0 && o.r.within 0 0 then
        some ((s.push ⟨f.p.addMul (-2 * pow2 j) r.p, ⟨-pow2 j, pow2 j⟩⟩).nextF rest kr l) else none
  | _, _, _, _, _, _, _, _ => none

def St.fwide (s : St) (ka kb kc kr u i : Nat) : Option (St × Def) :=
  match s.body, s.facts.get i with
  | .op (.fma np nc) a b c :: rest, some f => (s.fmaPoly np nc a b c ka kb kc (kr + 1074)).bind fun p =>
      let e := pow2 u / 2
      let r := f.r.near 0 e
      if kr + u ≤ 2040 && (p.sub f.p).allDvd 0 && f.r.within (1 - pow2 (53 + u)) (pow2 (53 + u) - 1) then
        let t := ((s.newAtom r).push ⟨.var s.nA, r⟩).push ⟨f.p.sub (.var s.nA), ⟨-e, e⟩⟩
        some ({ t with wide := s.wide.set (kr, s.nF) s.cur, cur := s.cur + 1, body := rest }, .wide s.cur kr) else none
  | _, _ => none

def St.fok (s : St) (ka kb kc kr u i : Nat) : Option St :=
  match s.body with
  | .op (.fmaOk np nc) a b c :: rest =>
    match s.fmaPoly np nc a b c ka kb kc (kr + 1074), s.facts.get i with
    | some p, some f =>
      if 52 ≤ ka && 52 ≤ kb && 52 ≤ kc && 52 ≤ kr && kr + u ≤ 2040 && (p.sub f.p).allDvd 0 &&
        f.r.within (1 - pow2 (53 + u)) (pow2 (53 + u) - 1) then some (s.nextNew rest (St.constFact 1)) else none
    | _, _ => none
  | .op (.freduceOk m) a _ _ :: rest => (s.viewF a ka).bind fun _ =>
      if 52 ≤ ka && ka + m ≤ 1074 && 1074 - m - ka ≤ 53 then some (s.nextNew rest (St.constFact 1)) else none
  | _ => none

def St.freduce (s : St) (k : Nat) : Option (St × Def) :=
  match s.body with
  | .op (.freduce m) a _ _ :: rest => (s.viewF a k).bind fun x =>
      let j := 1074 - m - k
      let e := pow2 j / 2
      let r := x.r.near j e
      if k + m ≤ 1074 && j ≤ 53 && s.cur < vbase then
        some (((((s.newAtom r).push ⟨.var s.nA, r⟩).push ⟨x.p.addMul (-pow2 j) (.var s.nA), ⟨-e, e⟩⟩).nextF rest k (s.nF + 1)),
          .rne x.p j) else none
  | _ => none

def St.fview (s : St) (n k k' i : Nat) (z : Cof) : Option St :=
  match s.viewF (.n n) k, s.facts.get i with
  | some f, some g => (s.addZeros z ((f.p.scale (pow2 (k - k'))).addMul (-pow2 (k' - k)) g.p)).bind fun d =>
      if d.allDvd 0 && g.r.within (1 - pow2 62) (pow2 62 - 1) then some (s.bind (vnode k' n) i) else none
  | _, _ => none

/-- The bits of a double with the integer `x` on the grid `k`, if its binade is known. -/
def bitsOfF (k : Nat) (x : Fact) : Option Fact :=
  if k ≤ 2040 then
    if x.r.within (pow2 52) (pow2 53) then some ⟨x.p.add (.const (k * pow2 52)), x.r.add (.pt (k * pow2 52))⟩
    else if x.r.within (-pow2 53) (-pow2 52) then
      some ⟨(Poly.const (pow2 63 + k * pow2 52)).sub x.p, (Rng.pt (pow2 63 + k * pow2 52)).sub x.r⟩
    else none
  else none

def St.fbits (s : St) (n k : Nat) : Option St :=
  (s.viewF (.n n) k).bind fun x => (bitsOfF k x).map fun f => (s.push f).bind n s.nF

def St.fint (s : St) (n k i : Nat) : Option St :=
  match s.ofAtom (.n n), s.facts.get i with
  | some f, some x => (bitsOfF k x).bind fun g =>
      if n < vbase && (f.p.sub g.p).allDvd (pow2 64) then some (s.bind (vnode k n) i) else none
  | _, _ => none

/-- Under the assignment the word of fact `f` is that of `src`, with the sign turned if asked, and `r` is its view. -/
def St.fcaseAt (s : St) (f : Fact) (k : Nat) (r : Poly) (src : Atom × Bool) (asg : List (Nat × Int)) : Option Rng :=
  match s.ofAtom src.1, s.viewF src.1 k with
  | some g, some v =>
    if (((f.p.sub g.p).add (.const (if src.2 then pow2 63 else 0))).subst asg).allDvd (pow2 64) &&
      ((r.addMul (if src.2 then 1 else -1) v.p).subst asg).allDvd 0 then some (v.r.scale (if src.2 then -1 else 1)) else none
  | _, _ => none

def St.fcases (s : St) (n k : Nat) (atoms : List Nat) (r : Poly) (srcs : List (Atom × Bool)) : Option St :=
  (s.ofAtom (.n n)).bind fun f =>
    (enum s.atoms (fun idx asg => s.fcaseAt f k r (srcs.getD idx (.c 0, false)) asg) atoms 0 []).bind fun g =>
      if n < vbase && g.within (1 - pow2 62) (pow2 62 - 1) then some ((s.push ⟨r, g⟩).bind (vnode k n) s.nF) else none

/-- `xor` with a word that has at most its top bit set is an addition. -/
def St.xorTop (s : St) : Option St :=
  match s.body with
  | .op .xor a b _ :: rest =>
    match s.ofAtom a, s.ofAtom b with
    | some x, some y =>
      if x.p.allDvd (pow2 63) || y.p.allDvd (pow2 63) then some (s.nextNew rest ⟨x.p.add y.p, x.r.add y.r⟩) else none
    | _, _ => none
  | _ => none

def St.doInSum (s : St) (cx : Ctx) (k : Nat) : Option St :=
  (cx.spec.inp.sums[k]?).bind fun e =>
    (s.feOf cx.spec.inp.words (inAt cx.nIn) e.1).map fun p => s.push ⟨p, e.2⟩

def St.doInRel (s : St) (cx : Ctx) (k : Nat) : Option St :=
  (cx.spec.inp.rels[k]?).bind fun e =>
    (s.relOf cx.spec.inp.words (inAt cx.nIn) e.1).map fun p => s.push ⟨p, e.2⟩

def St.doLin (s : St) (c0 : Int) (l : Lin) (mono : Bool) : Option St :=
  (s.lin l (St.constFact c0)).bind fun f =>
    if mono then (f.p.range s.atoms).map fun r => s.push ⟨f.p, f.r.meet r⟩ else some (s.push f)

def St.doMul (s : St) (i : Nat) (j : Nat) : Option St :=
  match s.facts.get i, s.facts.get j with
  | some f, some g => some (s.push ⟨f.p.mul g.p, if i = j then f.r.sq else f.r.mul g.r⟩)
  | _, _ => none

def St.doDiv (s : St) (i : Nat) (d : Int) : Option St :=
  (s.facts.get i).bind fun f =>
    if 0 < d && f.p.allDvd d then some (s.push ⟨f.p.divBy d, f.r.exactDiv d⟩) else none

def St.doBoolSq (s : St) (i : Nat) : Option St :=
  (s.facts.get i).bind fun f =>
    if f.r.within 0 1 then some (s.push ⟨(f.p.mul f.p).sub f.p, .pt 0⟩) else none

def St.doRefine (s : St) (i : Nat) (k : Int) (l : Lin) : Option St :=
  (s.facts.get i).bind fun f => (s.refineAt f k l []).map fun r =>
    { s with facts := s.facts.set ⟨f.p, r⟩ i }

def St.doRefineCases (s : St) (i : Nat) (atoms : List Nat) (hints : List (List (Int × Lin))) : Option St :=
  (s.facts.get i).bind fun f =>
    (enum s.atoms (fun idx asg => s.refineAll f asg (hints.getD idx [])) atoms 0 []).map fun r =>
      { s with facts := s.facts.set ⟨f.p, r⟩ i }

def St.doCong (s : St) (i : Nat) (d : Int) (r : Int) : Option St :=
  (s.facts.get i).bind fun f =>
    if 0 < d && (f.p.sub (.const r)).allDvd d then
      some { s with facts := s.facts.set ⟨f.p, f.r.residue d r⟩ i } else none

def St.doTighten (s : St) (a : Nat) (i : Nat) : Option St :=
  (s.facts.get i).bind fun f =>
    if f.p = .var a && a < monoBase then some { s with atoms := s.atoms.set f.r a } else none

def St.doRenode (s : St) (n : Nat) (j : Nat) (z : Cof) : Option St :=
  match s.ofAtom (.n n), s.facts.get j with
  | some f, some g => (s.addZeros z (f.p.sub g.p)).bind fun d =>
      if d.allDvd (pow2 64) then some (s.bind n j) else none
  | _, _ => none

def St.doRaw (s : St) (h : Nat) : Option St :=
  match s.body with
  | .op o a b c :: rest => (s.rawOp o a b c h).map (s.nextNew rest)
  | _ => none

def St.doAlias (s : St) (i : Nat) (h : Nat) : Option St :=
  match s.body with
  | .op o a b c :: rest =>
    match s.rawOp o a b c h, s.facts.get i with
    | some f, some g => if (f.p.sub g.p).allDvd (pow2 64) then some (s.next rest i) else none
    | _, _ => none
  | _ => none

def St.doProdHi (s : St) (i : Nat) (j : Nat) (l : Nat) (h : Nat) : Option St :=
  match s.body with
  | .op .umulh a b _ :: rest =>
    match s.viewU a 64 i, s.viewU b 64 j with
    | some x, some y => if s.isSplit (x.p.mul y.p) 64 1 l h then some (s.next rest h) else none
    | _, _ => none
  | .op .smulh a b _ :: rest =>
    match s.viewS a 64 i, s.viewS b 64 j with
    | some x, some y => if s.isSplit (x.p.mul y.p) 64 1 l h then some (s.next rest h) else none
    | _, _ => none
  | .op .mul52hi a b _ :: rest =>
    match s.viewU a 52 i, s.viewU b 52 j with
    | some x, some y => if s.isSplit (x.p.mul y.p) 52 1 l h then some (s.next rest h) else none
    | _, _ => none
  | _ => none

def St.doProdLo (s : St) (i : Nat) (j : Nat) (l : Nat) : Option St :=
  match s.body, s.facts.get l with
  | .op .mul52lo a b _ :: rest, some f =>
    match s.viewU a 52 i, s.viewU b 52 j with
    | some x, some y =>
      if f.r.within 0 (pow2 52 - 1) && ((x.p.mul y.p).sub f.p).allDvd (pow2 52) then some (s.next rest l) else none
    | _, _ => none
  | .op .mul32u a b _ :: rest, some f =>
    match s.viewU a 32 i, s.viewU b 32 j with
    | some x, some y => if ((x.p.mul y.p).sub f.p).allDvd (pow2 64) then some (s.next rest l) else none
    | _, _ => none
  | .op .mul32s a b _ :: rest, some f =>
    match s.viewS a 32 i, s.viewS b 32 j with
    | some x, some y => if ((x.p.mul y.p).sub f.p).allDvd (pow2 64) then some (s.next rest l) else none
    | _, _ => none
  | _, _ => none

def St.doCarry (s : St) (i : Nat) (j : Nat) (k : Nat) (l : Nat) (h : Nat) : Option St :=
  match s.body with
  | .op (.carry w) a b c :: rest =>
    match s.viewU a w i, s.viewU b w j, s.viewU c 1 k with
    | some x, some y, some z => if s.isSplit ((x.p.add y.p).add z.p) w 1 l h then some (s.next rest h) else none
    | _, _, _ => none
  | .op (.borrow w) a b c :: rest =>
    match s.viewU a w i, s.viewU b w j, s.viewU c 1 k with
    | some x, some y, some z => if s.isSplit ((x.p.sub y.p).sub z.p) w (-1) l h then some (s.next rest h) else none
    | _, _, _ => none
  | .op .ltu a b _ :: rest =>
    match s.viewU a 64 i, s.viewU b 64 j with
    | some x, some y => if s.isSplit (x.p.sub y.p) 64 (-1) l h then some (s.next rest h) else none
    | _, _ => none
  | .op .lts a b _ :: rest =>
    match s.viewS a 64 i, s.viewS b 64 j with
    | some x, some y => if s.isSplit (x.p.sub y.p) 64 (-1) l h then some (s.next rest h) else none
    | _, _ => none
  | _ => none

def St.doSar (s : St) (i : Nat) (l : Nat) (h : Nat) : Option St :=
  match s.body with
  | .op .sar a (.c v) _ :: rest => (s.viewS a 64 i).bind fun x =>
      if s.isSplit x.p (min v.toNat 63) 1 l h then some (s.next rest h) else none
  | _ => none

def St.doSext (s : St) (i : Nat) : Option St :=
  match s.body with
  | .op (.sext w) (.n n) _ _ :: rest => (s.viewS (.n n) w i).map fun _ => s.next rest i
  | _ => none

def St.doCat (s : St) (ps : List Piece) (rawTop : Bool) : Option St :=
  match s.body with
  | st :: rest => (asCat st).bind fun l => (s.cat rawTop l ps 0).map (s.nextNew rest)
  | _ => none

def St.doNonzero (s : St) : Option St :=
  match s.body with
  | .op .eqz a _ _ :: rest => (s.ofAtom a).bind fun f =>
      if f.r.within 1 (pow2 64 - 1) || f.r.within (1 - pow2 64) (-1) then
        some (s.nextNew rest (St.constFact 0)) else none
  | _ => none

def St.doDisj (s : St) (k : Nat) (a : Nat) : Option St :=
  match s.body with
  | .op .or x y _ :: rest => (s.disj rest x y k a).orElse fun _ => s.disj rest y x k a
  | .op .xor x y _ :: rest => (s.disj rest x y k a).orElse fun _ => s.disj rest y x k a
  | _ => none

def St.doCases (s : St) (atoms : List Nat) (r : Poly) : Option St :=
  match s.body with
  | st :: rest => (enum s.atoms (fun _ asg => s.caseAt st r asg) atoms 0 []).map fun g =>
      s.nextNew rest ⟨r, g⟩
  | _ => none

def St.doAssert (s : St) : Option St :=
  match s.body with
  | .assert a :: rest => (s.ofAtom a).bind fun f =>
      if f.r.within 1 (pow2 64 - 1) || f.r.within (1 - pow2 64) (-1) then some { s with body := rest } else none
  | _ => none

def St.doApp (s : St) (cx : Ctx) (which : Nat) (sums : List Nat) : Option St :=
  match s.body with
  | .app f args k :: rest => (cx.calls[which]?).bind fun e =>
      if e.1 = f && s.sideOk cx.spec.m e.2.inp (listAt args) sums then
        some { s with body := rest, cur := s.cur + k, last := some ⟨s.cur, k, e.2, args⟩ } else none
  | _ => none

def St.doAppSum (s : St) (k : Nat) : Option St :=
  s.last.bind fun c => (c.spec.out.sums[k]?).bind fun e =>
    (s.feOf c.spec.out.words (outAt c) e.1).map fun p => s.push ⟨p, e.2⟩

def St.doAppRel (s : St) (k : Nat) : Option St :=
  s.last.bind fun c => (c.spec.out.rels[k]?).bind fun e =>
    (s.relOf c.spec.out.words (outAt c) e.1).map fun p => s.push ⟨p, e.2⟩

def St.doAppElem (s : St) (cx : Ctx) (k : Nat) : Option St :=
  s.last.bind fun c =>
    match c.spec.out.elems[k]?, c.spec.prog.outs[k]?, s.fesOf c.spec.inp.words (listAt c.args) c.spec.inp.elems with
    | some e, some v, some ins =>
      match s.feOf c.spec.out.words (outAt c) e, (linesPoly cx.spec.m c.spec.prog.lines ins).bind (·[v]?) with
      | some p, some q =>
        if c.spec.m % cx.spec.m = 0 then
          some (s.pushMult (p.sub q)) else none
      | _, _ => none
    | _, _, _ => none

def St.doFeIn (s : St) (cx : Ctx) (j : Nat) : Option St :=
  (cx.spec.inp.elems[j]?).bind fun e =>
    (s.feOf cx.spec.inp.words (inAt cx.nIn) e).map fun p => { s with fe := s.fe.set p j }

def St.doLine (s : St) (cx : Ctx) : Option St :=
  match s.lines with
  | e :: rest => (exprPoly cx.spec.m s.fe.get e).map fun p =>
      { s with fe := s.fe.set p s.nV, nV := s.nV + 1, lines := rest }
  | [] => none

def St.doSkipLine (s : St) : Option St :=
  match s.lines with
  | _ :: rest => some { s with nV := s.nV + 1, lines := rest }
  | [] => none

def St.doCut (s : St) (cx : Ctx) (j : Nat) (g : Poly) (l : Lin) (z : Cof) (mz : Cof) : Option St :=
  match s.fe.get j, s.lin l ⟨g, .pt 0⟩ with
  | some p, some f => (s.addZeros z (f.p.sub p)).bind fun d => (s.addMults mz d).bind fun d =>
      if d.allDvd cx.spec.m then some { s with fe := s.fe.set f.p j } else none
  | _, _ => none

/-- Adds to `acc` the entries of `t` at the given keys that satisfy `ok`. -/
def Trie.restrict {α : Type} (t : Trie α) (ok : α → Bool) : List Nat → Trie α → Trie α
  | [], acc => acc
  | k :: r, acc =>
    match t.get k with
    | some v => Trie.restrict t ok r (if ok v then acc.set v k else acc)
    | none => Trie.restrict t ok r acc

/-- An empty map for a few keys below `n` (to be set middle first) and new ones from `n` on. -/
def Trie.fresh {α : Type} (n : Nat) : Trie α := .node n (.gap 0 0 false) (.gap n 6 true)

def St.doPrune (s : St) (facts nodes atoms mults vars : List Nat) : St :=
  let fs := s.facts.restrict (fun _ => true) facts (.fresh s.nF)
  { s with
    facts := fs
    rep := s.rep.restrict (fun j => (fs.get j).isSome) nodes (.fresh s.cur)
    wide := s.wide.restrict (fun e => (fs.get e.2).isSome) nodes .leaf
    atoms := s.atoms.restrict (fun _ => true) atoms (.fresh s.nA)
    mults := s.mults.restrict (fun _ => true) mults (.fresh s.nM)
    fe := s.fe.restrict (fun _ => true) vars (.fresh s.nV)
    last := none }

def St.doAssume (s : St) (k : Nat) : Option St :=
  (s.guess[k]?).bind fun e => (s.rep.get e.1).bind fun i => (s.facts.get i).bind fun f =>
    if e.1 < vbase && f.r.within e.2.lo (e.2.lo + (pow2 64 - 1)) then
      some { s with facts := s.facts.set ⟨f.p, f.r.meet e.2⟩ i } else none

/-- Commands that define no atom. -/
def step0 (cx : Ctx) (s : St) : Cmd → Option St
  | .assume k => s.doAssume k
  | .prune a b c d e => some (s.doPrune a b c d e)
  | .inSum k => s.doInSum cx k
  | .inRel k => s.doInRel cx k
  | .inMult k => s.dvdMult cx.spec.m cx.spec.inp (inAt cx.nIn) k
  | .appMult k => s.last.bind fun c => s.dvdMult cx.spec.m c.spec.out (outAt c) k
  | .multComb z mz => ((s.addZeros z .nil).bind (s.addMults mz)).map s.pushMult
  | .lin c0 l mono => s.doLin c0 l mono
  | .mul i j => s.doMul i j
  | .div i d => s.doDiv i d
  | .boolSq i => s.doBoolSq i
  | .reexp i z => (s.facts.get i).bind fun f => (s.addZeros z f.p).map fun p => s.push ⟨p, f.r⟩
  | .refine i k l => s.doRefine i k l
  | .refineCases i atoms hints => s.doRefineCases i atoms hints
  | .cong i d r => s.doCong i d r
  | .tighten a i => s.doTighten a i
  | .renode n j z => s.doRenode n j z
  | .skip n => (skipStmts n s.cur s.body).map fun r => { s with cur := r.1, body := r.2 }
  | .raw h => s.doRaw h
  | .alias i h => s.doAlias i h
  | .prodHi i j l h => s.doProdHi i j l h
  | .prodLo i j l => s.doProdLo i j l
  | .carry i j k l h => s.doCarry i j k l h
  | .sar i l h => s.doSar i l h
  | .sext i => s.doSext i
  | .cat ps rawTop => s.doCat ps rawTop
  | .nonzero => s.doNonzero
  | .disj k a => s.doDisj k a
  | .cases atoms r => s.doCases atoms r
  | .assert => s.doAssert
  | .app which sums => s.doApp cx which sums
  | .appSum k => s.doAppSum k
  | .appRel k => s.doAppRel k
  | .appElem k => s.doAppElem cx k
  | .feIn j => s.doFeIn cx j
  | .line => s.doLine cx
  | .fexact ka kb kc kr m l => s.fexact ka kb kc kr m l
  | .fnear ka kb kc kr m t i h p a b l => s.fnear ka kb kc kr m t i h p a b l
  | .fview n k k' i z => s.fview n k k' i z
  | .fok ka kb kc kr u i => s.fok ka kb kc kr u i
  | .fbits n k => s.fbits n k
  | .fint n k i => s.fint n k i
  | .fcases n k atoms r srcs => s.fcases n k atoms r srcs
  | .xorTop => s.xorTop
  | .skipLine => s.doSkipLine
  | .cut j g l z mz => s.doCut cx j g l z mz
  | _ => none

/-- A new atom for node `n`, with a fact that is bound to the node. -/
def St.wordAtom (s : St) (n : Nat) (r : Rng) : St × Def :=
  (((s.newAtom r).push ⟨.var s.nA, r⟩).bind n s.nF, .word r.lo n)

def St.doSplit (s : St) (i : Nat) (k : Nat) : Option (St × Def) :=
  (s.facts.get i).map fun f =>
    let r := f.r.fdiv (pow2 k)
    (((s.newAtom r).push ⟨.var s.nA, r⟩).push ⟨f.p.addMul (-(pow2 k)) (.var s.nA), ⟨0, pow2 k - 1⟩⟩, .div f.p k)

def St.doAtomise (s : St) (i : Nat) : Option (St × Def) :=
  (s.facts.get i).map fun f =>
    (((s.newAtom f.r).push ⟨.var s.nA, f.r⟩).push ⟨f.p.sub (.var s.nA), .pt 0⟩, .div f.p 0)

def St.doBool (s : St) : Option (St × Def) :=
  match s.body with
  | .op o _ _ _ :: rest =>
    if isBoolOp o then
      let r := s.wordAtom s.cur ⟨0, 1⟩
      some ({ r.1 with cur := s.cur + 1, body := rest }, r.2) else none
  | _ => none

def St.doAndLe (s : St) (i : Nat) : Option (St × Def) :=
  match s.body with
  | .op .and a b _ :: rest => ((s.viewU a 64 i).orElse fun _ => s.viewU b 64 i).map fun f =>
      let r := s.wordAtom s.cur ⟨0, f.r.hi⟩
      ({ r.1 with cur := s.cur + 1, body := rest }, r.2)
  | _ => none

def St.doAppWord (s : St) (j : Nat) : Option (St × Def) :=
  s.last.bind fun c =>
    if j % vbase < c.nOut && c.base + c.nOut ≤ vbase then some (s.wordAtom (c.base + j) (wordRng c.spec.out.words j)) else none

/-- Commands that define the atom `s.nA`. -/
def step1 (cx : Ctx) (s : St) : Cmd → Option (St × Def)
  | .fround ka kb kc kr u m i => s.fround ka kb kc kr u m i
  | .fwide ka kb kc kr u i => s.fwide ka kb kc kr u i
  | .freduce k => s.freduce k
  | .input i => if i % vbase < cx.nIn then some (s.wordAtom i (wordRng cx.spec.inp.words i)) else none
  | .inDvd k i => s.dvdAtom cx.spec.inp (inAt cx.nIn) k i
  | .appDvd k i => s.last.bind fun c => s.dvdAtom c.spec.out (outAt c) k i
  | .havoc n lo => some (s.wordAtom n ⟨lo, lo + (pow2 64 - 1)⟩)
  | .split i k => s.doSplit i k
  | .atomise i => s.doAtomise i
  | .bool => s.doBool
  | .andLe i => s.doAndLe i
  | .appWord j => s.doAppWord j
  | _ => none

def Cmd.definesAtom : Cmd → Bool
  | .fround .. | .fwide .. | .freduce _ | .input _ | .havoc .. | .split .. | .atomise _ | .bool | .andLe _ | .appWord _ | .inDvd .. | .appDvd .. => true
  | _ => false

def Def.varsLt (n : Nat) : Def → Bool
  | .div p _ => p.varsLt n
  | .rne p _ => p.varsLt n
  | .quot p _ => p.varsLt n
  | .wide .. => true
  | .word .. => true

def step (cx : Ctx) (s : St) (c : Cmd) : Option St :=
  if c.definesAtom then
    (step1 cx s c).bind fun r =>
      if s.nA < monoBase && r.2.varsLt s.nA then some { r.1 with nA := s.nA + 1 } else none
  else (step0 cx s c).map fun s' => { s' with nA := s.nA }

def run (cx : Ctx) : List Cmd → St → Option St
  | [], s => some s
  | c :: r, s => (step cx s c).bind (run cx r)

def elemsOk (cx : Ctx) (s : St) (at' : Nat → Option Atom) : List Fe → List Nat → List (Cof × Cof) → Bool
  | [], [], _ => true
  | e :: es, v :: vs, h :: hs =>
    (match s.feOf cx.spec.out.words at' e, s.fe.get v with
     | some p, some q =>
       match (s.addZeros h.1 (p.sub q)).bind (s.addMults h.2) with
       | some d => d.allDvd cx.spec.m
       | none => false
     | _, _ => false) && elemsOk cx s at' es vs hs
  | _, _, _ => false

def finish (cx : Ctx) (f : Fn) (s : St) (h : Final) : Bool :=
  s.body.isEmpty && s.lines.isEmpty && s.sideOk cx.spec.m cx.spec.out (listAt f.outs) h.sums &&
    elemsOk cx s (listAt f.outs) cx.spec.out.elems cx.spec.prog.outs h.elems

def endNode : Nat → List Stmt → Nat
  | i, [] => i
  | i, s :: r => endNode (i + s.width) r

def initSt (spec : Spec) (f : Fn) : St :=
  { cur := f.nIn, body := f.body, nV := spec.inp.elems.length, lines := spec.prog.lines }

/-- The certificate shows that `f` meets `spec`, given the specifications of the functions it calls. -/
def check (spec : Spec) (calls : List (Nat × Spec)) (f : Fn) (cert : List Cmd) (h : Final) : Bool :=
  let cx : Ctx := ⟨spec, f.nIn, calls⟩
  wfBody f.nIn f.body && endNode f.nIn f.body ≤ vbase && f.outs.all (·.lt vbase) &&
    match run cx cert (initSt spec f) with
    | some s => finish cx f s h
    | none => false

/-- The same, if the nodes named in `A` lie in their ranges. -/
def checkIf (spec : Spec) (A : List (Nat × Rng)) (calls : List (Nat × Spec)) (f : Fn) (cert : List Cmd) (h : Final) : Bool :=
  let cx : Ctx := ⟨spec, f.nIn, calls⟩
  wfBody f.nIn f.body && endNode f.nIn f.body ≤ vbase && f.outs.all (·.lt vbase) &&
    match run cx cert { initSt spec f with guess := A } with
    | some s => finish cx f s h
    | none => false

end NistP.Arith
