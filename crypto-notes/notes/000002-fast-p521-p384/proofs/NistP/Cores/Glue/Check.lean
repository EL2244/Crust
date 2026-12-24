import NistP.Arith.Net
import NistP.Word.Outline
/-!
# Programs that call verified routines and combine their results limb by limb

The checker walks the body of a word function.  For each node it keeps a linear form in earlier words and a range.
Calls and embedded parts are taken by their descriptions (`Stage`); groups of words that are selected by one
index become one selection among elements.  The result is a list of facts about residues.
-/
namespace NistP.Arith.Glue
open Isa Isa.Sym NistP.Arith.Net NistP.Word

/-- An integer congruent to a word modulo 2^64, and its range. -/
structure Form where
  a : NF
  r : Rng
  deriving Repr, Inhabited

/-- Bits `lo .. lo+len-1` of the word `src`. -/
structure Idx where
  src : Nat
  lo : Nat
  len : Nat
  deriving DecidableEq, Repr, Inhabited

def Idx.val (σ : Nat → W) (x : Idx) : Nat := ((σ x.src).toNat >>> x.lo) % 2 ^ x.len

inductive Src where
  | call (f : Nat)
  | part (h : Fn)
  deriving Repr, Inhabited

structure Stage where
  i : Side
  o : Side
  src : Src
  deriving Repr, Inhabited

/-- The step number of a selection by bits `lo .. lo+len-1`; the arguments of such a step are the index and the alternatives. -/
def pickId (lo len : Nat) : Nat := 2 ^ 20 + 128 * lo + len

inductive Cmd where
  | walk (n : Nat)                        -- n statements
  | call (s : FStep)                      -- the next statement, a call
  | part (s : FStep) (p : Occ)            -- an embedded part
  | pick (s : FStep) (nodes : List (Nat × Int))   -- the weighted sum of selected words
  deriving Repr, Inhabited

def Cmd.fact : Cmd → Option FStep
  | .walk _ => none
  | .call s | .part s _ | .pick s _ => some s

structure St where
  cur : Nat
  body : List Stmt
  form : Trie Form
  idx : Trie Idx
  rev : Trie (Idx × Nat)                -- a word ↦ a slice of it and the node that holds the slice
  sel : Trie (Idx × Int × List NF)     -- the node, read from the lower end on, is the chosen form
  sums : List (NF × Rng)
  dvds : List (NF × Int)
  rels : List (RE × Rng)
  vars : Trie NF
  nV : Nat
  grids : List Nat := []               -- views of doubles are followed on the grids `g - 1`
  deriving Inhabited

def NF.addMul (a : NF) (c : Int) (b : NF) : NF := ⟨addTerms c b.terms a.terms, a.c + c * b.c⟩

def Form.atom (k : Nat) (r : Rng) : Form := ⟨⟨[(k, r.lo, 1)], 0⟩, r⟩
def Form.const (c : Int) : Form := ⟨⟨[], c⟩, ⟨c, c⟩⟩

def Form.addMul (x : Form) (c : Int) (y : Form) : Form :=
  ⟨NF.addMul x.a c y.a, if 0 ≤ c then ⟨x.r.lo + c * y.r.lo, x.r.hi + c * y.r.hi⟩ else ⟨x.r.lo + c * y.r.hi, x.r.hi + c * y.r.lo⟩⟩

def formOf (t : Trie Form) : Atom → Form
  | .c v => .const v.toInt
  | .n k => (t.get k).getD (.atom k Rng.full)

/-- The form of a word read from the lower end `lo` on. -/
def view (t : Trie Form) (lo : Int) : Atom → Option Form
  | .c v => some (.const (dec lo v))
  | .n k => let f := formOf t (.n k); if lo ≤ f.r.lo ∧ f.r.hi < lo + 2 ^ 64 then some f else none

/-- The form of word `j` of a side. -/
def viewAt (t : Trie Form) (at' : List Atom) (rs : Ranges) (j : Nat) : Option Form :=
  (listAt at' j).bind (view t (rs.get j).lo)

def feForm (t : Trie Form) (at' : List Atom) (rs : Ranges) : Fe → Option Form
  | [] => some (.const 0)
  | (j, w) :: r => (viewAt t at' rs j).bind fun f =>
      (feForm t at' rs r).map fun g => g.addMul w f

def feForms (t : Trie Form) (at' : List Atom) (rs : Ranges) : List Fe → Option (List NF)
  | [] => some []
  | e :: r => (feForm t at' rs e).bind fun f => (feForms t at' rs r).map (f.a :: ·)

def NF.same (a b : NF) : Bool :=
  let d := NF.addMul (NF.addMul ⟨[], 0⟩ 1 a) (-1) b
  d.c == 0 && d.terms.all (·.2.2 == 0)

def subLin (vars : Trie NF) : List (Nat × Int) → NF → Option NF
  | [], a => some a
  | (i, c) :: r, a => (vars.get i).bind fun b => subLin vars r (NF.addMul a (-c) b)

def isLin (m : Nat) (vars : Trie NF) (a : NF) (l : Lin) : Bool :=
  match subLin vars l.terms ⟨addTerms 1 a.terms [], a.c - l.c⟩ with
  | none => false
  | some d => d.c % m == 0 && d.terms.all (·.2.2 % m == 0)

def areLin (m : Nat) (vars : Trie NF) : List NF → List Lin → Bool
  | [], [] => true
  | a :: r, l :: s => isLin m vars a l && areLin m vars r s
  | _, _ => false

/-- A linear expression in the words `at'`. -/
def exprNF (t : Trie Form) (at' : List Atom) (rs : Ranges) : Expr → Option NF
  | .var j => (viewAt t at' rs j).map (·.a)
  | .const c => some ⟨[], c⟩
  | .add a b => (exprNF t at' rs a).bind fun x => (exprNF t at' rs b).map (NF.addMul x 1)
  | .sub a b => (exprNF t at' rs a).bind fun x => (exprNF t at' rs b).map (NF.addMul x (-1))
  | .neg a => (exprNF t at' rs a).map (NF.addMul ⟨[], 0⟩ (-1))
  | .smul c a => (exprNF t at' rs a).map (NF.addMul ⟨[], 0⟩ c)
  | _ => none

def exprRE (t : Trie Form) (at' : List Atom) (rs : Ranges) : Expr → Option RE
  | .var j => (viewAt t at' rs j).map fun f => .leaf f.a
  | .const c => some (.leaf ⟨[], c⟩)
  | .add a b => (exprRE t at' rs a).bind fun x => (exprRE t at' rs b).map fun y => .add x y
  | .sub a b => (exprRE t at' rs a).bind fun x => (exprRE t at' rs b).map fun y => .add x (y.scale (-1))
  | .neg a => (exprRE t at' rs a).map (·.scale (-1))
  | .smul c a => (exprRE t at' rs a).map (·.scale c)
  | .mul a b => (exprRE t at' rs a).bind fun x => (exprRE t at' rs b).map fun y => .mul x y
  | .sq a => (exprRE t at' rs a).map fun x => .mul x x

def NF.dvd (d : Int) (a : NF) : Bool := a.c % d == 0 && a.terms.all (·.2.2 % d == 0)

/-- The words `at'` meet the side `d`, whose elements are the linear forms `args`. -/
def need (m : Nat) (s : St) (d : Side) (at' : List Atom) (args : List Lin) : Bool :=
  d.words.all (fun e => match viewAt s.form at' d.words e.1 with
    | some f => f.r.hi ≤ (d.words.get e.1).hi
    | none => false) &&
  d.sums.all (fun e => match feForm s.form at' d.words e.1 with
    | some f => (e.2.lo ≤ f.r.lo && f.r.hi ≤ e.2.hi) ||
        ((⟨[], 0⟩, ⟨0, 0⟩) :: s.sums).any (fun x => NF.same x.1 f.a && e.2.lo ≤ x.2.lo && x.2.hi ≤ e.2.hi)
    | none => false) &&
  d.rels.all (fun e => match exprRE s.form at' d.words e.1 with
    | some a => s.rels.any fun x => x.1 == a && e.2.lo ≤ x.2.lo && x.2.hi ≤ e.2.hi
    | none => false) &&
  d.dvds.all (fun e => match exprNF s.form at' d.words e.1 with
    | some a => NF.dvd e.2 (NF.addMul ⟨[], 0⟩ 1 a) ||
        s.dvds.any fun x => x.2 % e.2 == 0 && NF.dvd e.2 (NF.addMul (NF.addMul ⟨[], 0⟩ 1 a) (-1) x.1)
    | none => false) &&
  match feForms s.form at' d.words d.elems with
  | some l => areLin m s.vars l args
  | none => false

def learnWords (at' : List Atom) (rs : Ranges) : Ranges → Trie Form → Trie Form
  | [], t => t
  | (j, _) :: r, t =>
    match listAt at' j with
    | some (.n k) => learnWords at' rs r (t.set k (.atom k (rs.get j)))
    | _ => learnWords at' rs r t

def learnSums (t : Trie Form) (at' : List Atom) (rs : Ranges) : List (Fe × Rng) → List (NF × Rng)
  | [] => []
  | (e, r) :: l =>
    match feForm t at' rs e with
    | some f => (f.a, r) :: learnSums t at' rs l
    | none => learnSums t at' rs l

def learnDvds (t : Trie Form) (at' : List Atom) (rs : Ranges) : List (Expr × Int) → List (NF × Int)
  | [] => []
  | (e, d) :: l =>
    match exprNF t at' rs e with
    | some a => (a, d) :: learnDvds t at' rs l
    | none => learnDvds t at' rs l

def learnRels (t : Trie Form) (at' : List Atom) (rs : Ranges) : List (Expr × Rng) → List (RE × Rng)
  | [] => []
  | (e, r) :: l =>
    match exprRE t at' rs e with
    | some a => (a, r) :: learnRels t at' rs l
    | none => learnRels t at' rs l

def learn (s : St) (d : Side) (at' : List Atom) : Option St :=
  let t := learnWords at' d.words d.words s.form
  (feForms t at' d.words d.elems).map fun l =>
    { s with form := t, sums := learnSums t at' d.words d.sums ++ s.sums,
             dvds := learnDvds t at' d.words d.dvds ++ s.dvds,
             rels := learnRels t at' d.words d.rels ++ s.rels, vars := s.vars.setList s.nV l, nV := s.nV + l.length }

def isMask (t : Trie Form) : Atom → Option Nat
  | .c _ => none
  | .n k => let f := formOf t (.n k); if -1 ≤ f.r.lo ∧ f.r.hi ≤ 0 then some k else none

/-- An index, as bits of a word, with a strict upper bound. -/
def idxOf (s : St) : Atom → Option (Idx × Nat)
  | .c _ => none
  | .n k =>
    match s.idx.get k with
    | some x => if (isMask s.form (.n x.src)).isSome ∧ x.len = 1 ∧ x.lo < 64 then some (⟨x.src, 0, 1⟩, 2) else some (x, 2 ^ x.len)
    | none => (view s.form 0 (.n k)).map fun f => (⟨k, 0, 64⟩, f.r.hi.toNat + 1)

def lowest : List Form → Int
  | [] => 0
  | [f] => f.r.lo
  | f :: r => min f.r.lo (lowest r)

def highest : List Form → Int → Int
  | [], x => x
  | f :: r, x => highest r (max x f.r.hi)

/-- The node `s.cur` is the one of `fs` that `i` names. -/
def choose (s : St) (i : Idx) (fs : List Form) : St :=
  let lo := lowest fs
  if fs.all (fun f => lo ≤ f.r.lo && f.r.hi < lo + 2 ^ 64) then
    { s with form := s.form.set s.cur (.atom s.cur ⟨lo, highest fs lo⟩), sel := s.sel.set s.cur (i, lo, fs.map (·.a)) }
  else s

def St.put (s : St) (f : Form) : St := { s with form := s.form.set s.cur f }

def noteSel (s : St) (x : Atom) (alts : List Atom) : St :=
  match idxOf s x with
  | some (_, 1) => match alts with
    | a :: _ => s.put (formOf s.form a)
    | [] => s
  | some (i, n) => if n ≤ alts.length then choose s i ((alts.take n).map (formOf s.form)) else s
  | none => s

def tbit (imm : Nat) (x y z : Bool) : Bool := imm.testBit (4 * x.toNat + 2 * y.toNat + z.toNat)

def always (g h : Bool → Bool → Bool) : Bool := [false, true].all fun y => [false, true].all fun z => g y z == h y z

def Form.not (f : Form) : Form := (Form.const (-1)).addMul (-1) f

/-- The bitwise function `g` of two words, if it is a constant, an operand or its complement. -/
def bitwise (g : Bool → Bool → Bool) (y z : Form) : Option Form :=
  if always g (fun _ _ => false) then some (.const 0) else if always g (fun _ _ => true) then some (.const (-1))
  else if always g (fun a _ => a) then some y else if always g (fun _ b => b) then some z
  else if always g (fun a _ => !a) then some y.not else if always g (fun _ b => !b) then some z.not else none

def byMask (s : St) (k : Nat) (g : Bool → Bool → Bool → Bool) (y z : Atom) : Option St :=
  (bitwise (g false) (formOf s.form y) (formOf s.form z)).bind fun f =>
    (bitwise (g true) (formOf s.form y) (formOf s.form z)).map fun f' => choose s ⟨k, 0, 1⟩ [f, f']

/-- A bitwise operation one of whose operands is 0 or all ones. -/
def noteTern (s : St) (imm : Nat) (a b c : Atom) : St :=
  match (isMask s.form a).bind (byMask s · (fun m y z => tbit imm m y z) b c) with
  | some s' => s'
  | none =>
    match (isMask s.form b).bind (byMask s · (fun m y z => tbit imm y m z) a c) with
    | some s' => s'
    | none => ((isMask s.form c).bind (byMask s · (fun m y z => tbit imm y z m) a b)).getD s

def noteShift (s : St) (x y : Slice) : St :=
  let f := formOf s.form y.src
  if x.src = .c 0 ∧ y.lo = 0 ∧ (x.len + y.len = 64 ∨ (y.len ≤ 64 ∧ 0 ≤ f.r.lo ∧ f.r.hi < 2 ^ y.len)) then
    s.put ((Form.const 0).addMul (2 ^ x.len) f)
  else
    match y.src with
    | .c _ => s
    | .n k =>
      match s.rev.get k with
      | some (i, j) =>
        if x.src = .c 0 ∧ i = ⟨k, y.lo, y.len⟩ then s.put ((Form.const 0).addMul (2 ^ x.len) (formOf s.form (.n j))) else s
      | none => s

def noteSlice (s : St) (x : Slice) : St :=
  match x.src with
  | .c _ => s
  | .n k =>
    let f := formOf s.form (.n k)
    let s' := { s with idx := s.idx.set s.cur ⟨k, x.lo, x.len⟩, rev := s.rev.set k (⟨k, x.lo, x.len⟩, s.cur) }
    if 64 < x.len then s
    else if x.lo = 0 ∧ 0 ≤ f.r.lo ∧ f.r.hi < 2 ^ x.len then s'.put f
    else if x.lo ≤ 64 ∧ 0 ≤ f.r.lo ∧ f.r.hi < 2 ^ x.lo then s.put (.const 0)
    else s'.put (.atom s.cur ⟨0, 2 ^ x.len - 1⟩)

/-- What is learnt of the node that a statement defines. -/
def note (s : St) : Stmt → St
  | .op .add a b _ => s.put ((formOf s.form a).addMul 1 (formOf s.form b))
  | .op .sub a b _ => s.put ((formOf s.form a).addMul (-1) (formOf s.form b))
  | .op .mul a (.c v) _ => s.put ((Form.const 0).addMul v.toNat (formOf s.form a))
  | .op (.sext w) a _ _ =>
      let f := formOf s.form a
      if 0 < w ∧ w ≤ 64 ∧ -(2 ^ (w - 1) : Int) ≤ f.r.lo ∧ f.r.hi < 2 ^ (w - 1) then s.put f else s
  | .op .mux x a b => noteSel s x [b, a]
  | .op (.tern imm) a b c => noteTern s imm a b c
  | .op .and a b _ => noteTern s 0xc0 a b (.c 0)
  | .op .xor a b _ => noteTern s 0x3c a b (.c 0)
  | .sel x alts => noteSel s x alts
  | .cat [x, y] => noteShift s x y
  | .cat [x] => noteSlice s x
  | _ => s

def viewsOf (i : Nat) : List Atom → Option (List Atom)
  | [] => some []
  | a :: r => (vAtom i a).bind fun b => (viewsOf i r).map (b :: ·)

def lowZeros : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, x => if x % 2 = 0 then lowZeros f (x / 2) + 1 else 0

def firstView (t : Trie Form) (n : Nat) : List Nat → Option (Nat × Form)
  | [] => none
  | g :: r =>
    match t.get (g * vbase + n) with
    | some f => if 0 < g ∧ -2 ^ 62 < f.r.lo ∧ f.r.hi < 2 ^ 62 then some (g - 1, f) else firstView t n r
    | none => firstView t n r

/-- A grid on which the word is known as a double, and its form there. -/
def asDouble (s : St) : Atom → Option (Nat × Form)
  | .c v =>
    let k := lowZeros 1900 (F64.val v).natAbs
    if F64.expo v ≠ 2047 ∧ F64.val v % 2 ^ k = 0 then some (k, .const (F64.val v / 2 ^ k)) else none
  | .n n => if n < vbase then firstView s.form n s.grids else none

def sgn (b : Bool) : Int := if b then -1 else 1

/-- An exact `±(v * b) ± c` with a constant `v`. -/
def noteFma (s : St) (np nc : Bool) (v : W) (b c : Atom) : St :=
  match asDouble s (.c v), asDouble s b, asDouble s c with
  | some (ka, x), some (kb, y), some (kc, z) =>
    let k := s.cur / vbase - 1
    let f := ((Form.const 0).addMul (sgn np * x.a.c * 2 ^ (ka + kb - (k + 1074))) y).addMul
      (sgn nc * 2 ^ (kc - k)) z
    if (s.form.get s.cur).isNone ∧ k + 1074 ≤ ka + kb ∧ k ≤ kc ∧ k ≤ 2040 ∧ -2 ^ 53 ≤ f.r.lo ∧ f.r.hi ≤ 2 ^ 53 then s.put f else s
  | _, _, _ => s

/-- What is learnt of the view, as a double, of the node that a statement defines; `s.cur` names the view. -/
def noteAt (s : St) : Stmt → St
  | .sel x alts => ((viewsOf s.cur alts).map (noteSel s x)).getD s
  | .op .mux x a b => ((viewsOf s.cur [b, a]).map (noteSel s x)).getD s
  | .op .xor a (.c v) _ =>
    match vAtom s.cur a with
    | some b =>
      let f := formOf s.form b
      if v = 0x8000000000000000 ∧ -2 ^ 62 < f.r.lo ∧ f.r.hi < 2 ^ 62 then s.put ((Form.const 0).addMul (-1) f) else s
    | none => s
  | .op (.fma np nc) (.c v) b c => noteFma s np nc v b c
  | .op (.fma np nc) a (.c v) c => noteFma s np nc v a c
  | _ => s

def noteViews (t : Stmt) : List Nat → St → St
  | [], s => s
  | g :: r, s => noteViews t r (if 0 < g ∧ s.cur < vbase then
      { noteAt { s with cur := g * vbase + s.cur, body := [] } t with cur := s.cur, body := s.body } else s)

def walk : Nat → St → St
  | 0, s => s
  | n + 1, s =>
    match s.body with
    | [] => s
    | t :: r =>
      let s' := if (s.form.get s.cur).isSome then { note s t with form := s.form, idx := s.idx } else note s t
      let s' := noteViews t s.grids s'
      walk n { s' with cur := s.cur + t.width, body := r }

/-- The sum of the selected words, and the sums of their alternatives. -/
def gather (s : St) (x : Idx) (n : Nat) : List (Nat × Int) → Option (NF × List NF)
  | [] => some (⟨[], 0⟩, List.replicate n ⟨[], 0⟩)
  | (k, w) :: r =>
    match s.sel.get k, gather s x n r with
    | some (i, lo, fs), some (a, as) =>
      if i = x ∧ fs.length = n then
        some (⟨(k, lo, w) :: a.terms, 0⟩, List.zipWith (fun b f => NF.addMul b w f) as fs) else none
    | _, _ => none

def stage (m : Nat) (s : St) (g : Stage) (f : FStep) (ins outs : List Atom) : Option St :=
  if f.id < 2 ^ 20 && need m s g.i ins f.args && f.base == s.nV && f.n == g.o.elems.length then learn s g.o outs else none

/-- A number whose bits `i.lo ..` are those of the index. -/
def idxForm (m : Nat) (s : St) (i : Idx) : Option NF :=
  match isMask s.form (.n i.src) with
  | some _ => if i.lo = 0 ∧ i.len = 1 ∧ 1 < m then some (NF.addMul ⟨[], 0⟩ (-1) (formOf s.form (.n i.src)).a) else none
  | none => (view s.form 0 (.n i.src)).bind fun g => if g.r.hi < m then some g.a else none

def step (m : Nat) (gs : List Stage) (fn : Trie Stmt) (s : St) : Cmd → Option St
  | .walk n => some (walk n s)
  | .call f =>
    match s.body, gs[f.id]? with
    | .app c args k :: r, some g =>
      match g.src with
      | .call c' =>
        if c = c' ∧ sideBelow k g.o then
          (stage m s g f args ((List.range k).map fun j => .n (s.cur + j))).map fun s' =>
            { s' with cur := s.cur + k, body := r }
        else none
      | _ => none
    | _, _ => none
  | .part f p =>
    match gs[f.id]? with
    | some g =>
      match g.src with
      | .part h => if h.wf then (siteOf fn [h] p).bind fun x => stage m s g f x.2.1 x.2.2 else none
      | _ => none
    | none => none
  | .pick f nodes =>
    match nodes, f.args with
    | (k, _) :: _, x :: alts =>
      match s.sel.get k with
      | none => none
      | some (i, _) =>
        match gather s i alts.length nodes, idxForm m s i with
        | some (a, as), some g =>
          if f.id = pickId i.lo i.len ∧ i.len < 128 ∧ f.base = s.nV ∧ f.n = 1 ∧
              isLin m s.vars g x ∧ areLin m s.vars as alts then
            some { s with vars := s.vars.setList s.nV [a], nV := s.nV + 1 } else none
        | _, _ => none
    | _, _ => none

def run (m : Nat) (gs : List Stage) (fn : Trie Stmt) : List Cmd → St → Option St
  | [], s => some s
  | c :: r, s => (step m gs fn s c).bind (run m gs fn r)

def ins (fn : Fn) : List Atom := (List.range fn.nIn).map .n

def insertDown (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: r => if y < x then x :: y :: r else if x = y then y :: r else y :: insertDown x r

/-- The grids that the sides name, the coarsest first. -/
def gridsOf (gs : List Stage) (i : Side) : List Nat :=
  (i.words ++ gs.flatMap fun g => g.i.words ++ g.o.words).foldl (fun l e => if e.1 < vbase then l else insertDown (e.1 / vbase) l) []

def init (gs : List Stage) (fn : Fn) (i : Side) : Option St :=
  learn ⟨fn.nIn, fn.body, .nil, .nil, .nil, .nil, [], [], [], .nil, 0, gridsOf gs i⟩ i (ins fn)

def lastNode : Nat → List Stmt → Nat
  | i, [] => i
  | i, s :: r => lastNode (i + s.width) r

def check (m : Nat) (gs : List Stage) (i o : Side) (fn : Fn) (cert : List Cmd) (res : List Lin) : Bool :=
  wfBody fn.nIn fn.body && lastNode fn.nIn fn.body ≤ vbase && fn.outs.all (·.lt vbase) && sideBelow fn.nIn i &&
  match (init gs fn i).bind (run m gs (stmtTrie fn.body fn.nIn .nil) cert) with
  | some s => need m s o fn.outs res
  | none => false

end NistP.Arith.Glue
