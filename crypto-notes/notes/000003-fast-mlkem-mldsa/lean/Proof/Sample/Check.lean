import Proof.Sample.Eval
import Proof.Sample.Form
import Proof.Sample.Spec
/-!
# The check of a sampler

The code is cut at heads (the entry and chosen labels).  At a head, general registers are linear forms in the variables
1 the output, 2 the end of the input, 3 the stack pointer and 4 the return address at the call, 5 a number `k` such that
`m k + r` bytes are left, and 6 a position in the output.  A position is the number of entries so far, or both are at
least 256.  A way is a path from a head to the next head or the return, and is justified by a list of proof steps (`Act`).
A verdict says whether a candidate is accepted.
-/
namespace PQ.Sample
open Isa Isa.Core X86 Sym

structure Head where
  pc : Nat
  fixed : List (Loc × Val)
  lin : List (Loc × Form)
  m : Nat
  r : Nat
  k : Span
  c : Span
  rank : Nat
  deriving Repr, Inhabited

/-- Variables from 7 on. -/
inductive Def where
  | pop (t n : Nat)               -- the number of accepted candidates among t .. t+n-1 after the head
  | clamp (c : Form) (top : Int)
  deriving DecidableEq, Repr, Inhabited

/-- Bit `bit` of the node says that a candidate is accepted (refused, if `neg`). -/
structure Flag where
  node : Nat
  bit : Nat
  neg : Bool
  deriving DecidableEq, Repr, Inhabited

inductive Why where
  | compare (cone : List Nat)
  | tryAll (nodes : List Nat) (lo len : Nat) (cone : List Nat)
  deriving Repr, Inhabited

structure Item where
  flag : Flag
  val : List Slice
  why : Why
  deriving Repr, Inhabited

inductive Method where
  | cases (pre cone : List Nat) (counts : List (Nat × Form)) (tables : List Nat)
  | press (mask : Atom) (cone : List Nat) (lanes : List (Nat × Nat × List Nat)) (counts : List Nat)
  | all (asm : Nat) (pre : List Nat) (cones : List (List Nat))
  | most (asm : Nat) (tree pre : List Nat) (tops : List (Flag × Atom × List Nat))
  deriving Repr, Inhabited

inductive Act where
  | lin (i : Nat) (hints : List (Form × Form))
  | load (j d : Nat)
  | back (j : Nat)
  | group (items : List Item) (how : Method) (v j : Nat)
  | commit (c : Form)
  | show (i t : Nat) (cone : List Nat)
  | junk (c d : Form)
  | refine (asm : Nat) (D : Form) (front cone : List Nat) (lt eq gt : Bool) (v : Form) (a c0 : Int) (s : Span)
  | clamp (i : Nat) (D : Form) (front cone : List Nat) (c q : Form) (a delta top : Int) (v : Nat)
  deriving Repr, Inhabited

inductive Acts where
  | act (a : Act) (rest : Acts)
  | split (f : Form) (at_ : Int) (l r : Acts)
  | goto (h : Nat) (k c : Form) (hints : List (List (Form × Form)))
  | exit (c : Form) (hints : List (Form × Form))
  | dead (f : Form)
  deriving Repr, Inhabited

structure Leaf where
  defs : List Def
  shown : List (Nat × Nat × Bool)     -- nodes that are verdicts (candidates, if these are known): node, candidate, neg
  acts : Acts
  deriving Repr, Inhabited

structure Know where
  forms : Trie Form
  iv : Trie Span
  facts : List (Form × Span)
  src : Trie (Nat × Nat)      -- the node holds so many bits of the input from this bit after the head on
  pos : List Form
  t : Nat                     -- candidates whose values are stored
  ahead : Nat                 -- candidates whose stores are checked
  ready : List (Nat × Form × Store)   -- these stores: candidates, how many are accepted
  todo : List Store           -- oldest first
  seen : List Nat             -- positions in the list of loads
  flags : List (Nat × Nat × Bool)

/-- What is fixed for one way from a head. -/
structure Way where
  g : Shape
  x : Text
  h : Head
  R : Run
  leaf : Leaf
  ids : List Nat      -- all nodes that are not inputs

def Know.range (K : Know) (f : Form) : Option Span := rangeBy K.iv f K.facts

def Know.within (K : Know) (f : Form) (lo hi : Int) : Bool :=
  match K.range f with
  | some s => decide (lo ≤ s.1) && decide (s.2 ≤ hi)
  | none => false

def Know.form (K : Know) : Atom → Option Form
  | .c w => some (cst w.toInt)
  | .n i => K.forms.get i

def same64 (f g : Form) : Bool := multiple (2 ^ 64) (fsub f g)

def Head.left (h : Head) : Form := fadd (fmul h.m (var 5)) (cst h.r)

/-! ### Linear nodes -/

/-- The form of slices that begin at bit `at_`.  A hint gives the parts of a form below and in the slice. -/
def catForm (K : Know) : Nat → List Slice → List (Form × Form) → Option Form
  | _, [], _ => some []
  | at_, s :: r, hints =>
    match s.src with
    | .c v => (catForm K (at_ + s.len) r hints).map (fadd (cst (2 ^ at_ * s.nat v)))
    | .n i =>
      match K.forms.get i with
      | none => none
      | some f =>
        if s.lo = 0 ∧ 64 ≤ at_ + s.len then some (fmul (2 ^ at_) f) else
        match hints with
        | [] => none
        | (L, M) :: hints =>
          if decide (s.lo + s.len ≤ 64) && K.within L 0 (2 ^ s.lo - 1) && K.within M 0 (2 ^ s.len - 1) &&
              multiple (2 ^ (s.lo + s.len)) (fsub f (fadd L (fmul (2 ^ s.lo) M))) then
            (catForm K (at_ + s.len) r hints).map (fadd (fmul (2 ^ at_) M))
          else none

def linStmt (K : Know) (hints : List (Form × Form)) : Stmt → Option Form
  | .op .add a b _ => (K.form a).bind fun f => (K.form b).map (fadd f)
  | .op .sub a b _ => (K.form a).bind fun f => (K.form b).map (fsub f)
  | .op .mul a (.c w) _ => (K.form a).map (fmul w.toInt)
  | .cat l => catForm K 0 l hints
  | _ => none

def svForm (K : Know) (hints : List (Form × Form)) : SV → Option Form
  | .c w => some (cst w.toInt)
  | .n i => K.forms.get i
  | .cat l => catForm K 0 l hints
  | _ => none

/-! ### Comparisons -/

/-- The node is 1 if the form is negative (`true`) or zero (`false`), else 0. -/
def compareOf (K : Know) : Stmt → Option (Form × Bool)
  | .op .eqz a _ _ => (K.form a).bind fun f => if K.within f (1 - 2 ^ 64) (2 ^ 64 - 1) then some (f, false) else none
  | .op o a b c =>
    if o = .ltu ∨ (o = .borrow 64 ∧ c = .c 0) then
      (K.form a).bind fun f => (K.form b).bind fun g =>
        if K.within f 0 (2 ^ 64 - 1) && K.within g 0 (2 ^ 64 - 1) then some (fsub f g, true) else none
    else none
  | _ => none

/-- The sign of `f`, where `D` has the sign `s`. -/
def signOf (K : Know) (D : Form) (s : Int) (f : Form) : Option Int :=
  if same f D then some s else if same f (fmul (-1) D) then some (-s) else
  match K.range f with
  | some x => if 0 < x.1 then some 1 else if x.2 < 0 then some (-1) else if x.1 = 0 ∧ x.2 = 0 then some 0 else none
  | none => none

def frontVals (w : Way) (K : Know) (D : Form) (s : Int) : List Nat → Vals
  | [] => .nil
  | i :: r =>
    match (w.x.defs.get i).bind (compareOf K) with
    | some (f, lt) =>
      match signOf K D s f with
      | some u => (frontVals w K D s r).set i (whole (.c (W.ofBool (if lt then decide (u < 0) else decide (u = 0)))))
      | none => frontVals w K D s r
    | none => frontVals w K D s r

/-- The values contradict the assumption. -/
def refutes (v : Vals) (a : Atom × Bool) : Bool :=
  match const? (look v a.1) with
  | some u => (u != 0) != a.2
  | none => false

/-! ### What an observer may see -/

def taint (x : Text) : List Nat → Trie Unit → Trie Unit
  | [], t => t
  | i :: r, t =>
    match x.defs.get i with
    | some (.app ..) | some (.assert _) | none => taint x r t
    | some s => taint x r (bif s.atoms.all (·.isPub t) then t.set i () else t)

def marks : List Nat → Trie Unit
  | [] => .nil
  | i :: r => (marks r).set i ()

def Way.pub (w : Way) (fl : List (Nat × Nat × Bool)) : Trie Unit :=
  taint w.x w.ids (marks (List.range w.h.lin.length ++ fl.map (·.1)))

/-- An assumption of the way; it has to be public by the verdicts known so far. -/
def Way.asm (w : Way) (K : Know) (j : Nat) : Option (Atom × Bool) :=
  match w.R.asm[j]? with
  | some a => if !w.g.timed || a.1.isPub (w.pub K.flags) then some a else none
  | none => none

/-! ### Candidates -/

def follows (K : Know) : Nat → Nat → List Slice → Bool
  | _, left, [] => Nat.beq left 0
  | p, left, s :: r =>
    match s.src with
    | .c _ => false
    | .n i =>
      match K.src.get i with
      | some (o, len) => Nat.ble (s.lo + s.len) len && Nat.beq (o + s.lo) p && Nat.ble s.len left && follows K (p + s.len) (left - s.len) r
      | none => false

def isCand (w : Way) (K : Know) (t : Nat) (l : List Slice) : Bool := follows K (w.g.stride * t) w.g.bits (norm (fit l 64))

/-- For a word `a` below `2^bits`: the bit of the flag says that it is below `q`, or, if `neg`, that it is not. -/
def threshold (bits q : Nat) (f : Flag) : Stmt → Option Atom
  | .op o a (.c u) z =>
    if ((o = .ltu ∨ (o = .lts ∧ q < 2 ^ 63) ∨ (o = .borrow 64 ∧ z = .c 0) ∨ (o = .borrow 32 ∧ z = .c 0 ∧ bits ≤ 32 ∧ q < 2 ^ 32)) ∧ f.bit = 0 ∧ u.toNat = q ∧ f.neg = false) ∨
      (o = .sub ∧ bits ≤ f.bit ∧ f.bit < 64 ∧ q ≤ 2 ^ f.bit ∧ u.toNat % 2 ^ (f.bit + 1) = q ∧ f.neg = false) ∨
      (o = .add ∧ bits ≤ f.bit ∧ f.bit < 64 ∧ q ≤ 2 ^ f.bit ∧
        ((u.toNat % 2 ^ (f.bit + 1) + q = 2 ^ (f.bit + 1) ∧ f.neg = false) ∨ (u.toNat % 2 ^ (f.bit + 1) + q = 2 ^ f.bit ∧ f.neg = true)))
    then some a else none
  | .op o (.c u) a _ => if (o = .ltu ∨ (o = .lts ∧ q < 2 ^ 63)) ∧ f.bit = 0 ∧ u.toNat + 1 = q ∧ f.neg = true then some a else none
  | _ => none

def isLazy (x : Text) (i : Nat) : Bool := (x.defs.get i).any Stmt.isFlag

/-- Bits `lo .. lo+len-1` of the node are `z`. -/
def fix (v : Vals) (i lo len z : Nat) : Vals :=
  let l := fit (look v (.n i)) 64
  v.set i (norm (fit l lo ++ ⟨.c (BitVec.ofNat 64 z), 0, len⟩ :: skip l (lo + len)))

def setFlag (x : Text) (v : Vals) (f : Flag) (b : Bool) : Vals :=
  bif isLazy x f.node && Nat.beq f.bit 0 then v.set f.node (whole (.c (W.ofBool (b != f.neg)))) else fix v f.node f.bit 1 (b != f.neg).toNat

def fixAll (K : Know) (lo len z : Nat) : List Nat → Option Vals
  | [] => some .nil
  | i :: r =>
    match K.src.get i, fixAll K lo len z r with
    | some (o, n), some v => if o ≤ lo ∧ lo + len ≤ o + n ∧ n ≤ 64 then some (fix v i (lo - o) len z) else none
    | _, _ => none

def constIs (l : List Slice) (n : Nat) : Bool :=
  match const? (norm l) with
  | some u => Nat.beq u.toNat n
  | none => false

def tryOne (w : Way) (K : Know) (t : Nat) (it : Item) (nodes : List Nat) (lo len : Nat) (cone : List Nat) (z : Nat) : Bool :=
  match fixAll K lo len z nodes with
  | none => false
  | some v =>
    let v := evalAll w.x cone v
    let r := w.g.rule.take ((z >>> (w.g.stride * t - lo)) % 2 ^ w.g.bits)
    constIs (fit (skip (fit (look v (.n it.flag.node)) 64) it.flag.bit) 1) (r.isSome != it.flag.neg).toNat &&
    match r with
    | some y => constIs (fit (through v it.val) (8 * w.g.entry)) y
    | none => true

def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

def valueOk (w : Way) (K : Know) (t : Nat) (l : List Slice) : Bool :=
  match w.g.rule with
  | .below _ => isCand w K t l && Nat.ble w.g.bits (8 * w.g.entry)
  | _ => false

def itemOk (w : Way) (K : Know) (t : Nat) (it : Item) : Bool :=
  Nat.blt it.flag.bit 64 &&
  match it.why, w.g.rule with
  | .compare cone, .below q =>
    valueOk w K t it.val &&
    match (w.x.defs.get it.flag.node).bind (threshold w.g.bits q it.flag) with
    | some a => isCand w K t (look (evalAll w.x cone .nil) a)
    | none => false
  | .tryAll nodes lo len cone, _ =>
    Nat.ble lo (w.g.stride * t) && Nat.ble (w.g.stride * t + w.g.bits) (lo + len) && Nat.ble len 64 &&
      allBelow (tryOne w K t it nodes lo len cone) (2 ^ len)
  | _, _ => false

def itemsOk (w : Way) (K : Know) : Nat → List Item → Bool
  | _, [] => true
  | t, it :: r => itemOk w K t it && itemsOk w K (t + 1) r

/-! ### Gathering -/

def lane (e : Nat) (v : Vals) (s : Store) (j : Nat) : List Slice :=
  fit (skip (fit (look v (s.words.getD (e * j / 8) (.c 0))) 64) (8 * (e * j % 8))) (8 * e)

def laneIs (e : Nat) (v : Vals) (s : Store) (j : Nat) (val : List Slice) : Bool :=
  sameSlices (norm (lane e v s j)) (norm (fit (through v val) (8 * e)))

def lanesAre (e : Nat) (v : Vals) (s : Store) : Nat → List (List Slice) → Bool
  | _, [] => true
  | j, x :: r => laneIs e v s j x && lanesAre e v s (j + 1) r

def countOk (K : Know) (v : Vals) (var_ p : Nat) (c : Nat × Form) : Bool :=
  let f := fadd c.2 (fmul (c.2.getD var_ 0) (fsub (cst p) (var var_)))
  match ofNorm (look v (.n c.1)) with
  | .c u => same64 f (cst u.toInt)
  | .n j => (K.forms.get j).any (same64 f)
  | _ => false

def tableOk (w : Way) (v : Vals) (j : Nat) : Bool :=
  match w.R.loads[j]? with
  | some ⟨a, size, _, some (b, off, al)⟩ =>
    match const? (look v a) with
    | some u => alignOk w.x.g.al b (off + u) al && Nat.blt b w.x.g.nData && accOk (dataRegions 0 w.x.g.p.data) b (off + u).toNat size false
    | none => false
  | _ => false

/-- All patterns of verdicts; `got` are the accepted values so far, the last first. -/
def cases (w : Way) (last : Vals → List (List Slice) → Bool) : List Item → Vals → List (List Slice) → Bool
  | [], v, got => last v got.reverse
  | it :: r, v, got => cases w last r (setFlag w.x v it.flag false) got && cases w last r (setFlag w.x v it.flag true) (it.val :: got)

def flagBits : List Item → List Slice
  | [] => []
  | it :: r => ⟨.n it.flag.node, it.flag.bit, 1⟩ :: flagBits r

def isMask (w : Way) (items : List Item) (cone : List Nat) (a : Atom) : Bool :=
  items.all (!·.flag.neg) && Nat.ble items.length 64 &&
    sameSlices (norm (look (evalAll w.x cone .nil) a)) (norm (fit (flagBits items) 64))

def isOp (x : Text) (i : Nat) (o : Op) (a b : Atom) : Bool := (x.defs.get i).any (·.same (.op o a b (.c 0)))

/-- Lane `j` of a compression: nodes `p = pdep (2^j) mask` and `x = tzcnt p`. -/
def pressLanes (w : Way) (s : Store) (items : List Item) (mask : Atom) : Nat → List (Nat × Nat × List Nat) → Bool
  | j, [] => Nat.ble items.length j
  | j, (p, x, cone) :: r =>
    isOp w.x p .pdep (.c (BitVec.ofNat 64 (2 ^ j))) mask && isOp w.x x .tzcnt (.n p) (.c 0) &&
    allBelow (fun t => Nat.blt t j ||
      laneIs w.g.entry (evalAll w.x cone ((Trie.nil.set p (whole (.c (BitVec.ofNat 64 (2 ^ t))))).set x (whole (.c (BitVec.ofNat 64 t))))) s j
        (items.getD t default).val) items.length &&
    pressLanes w s items mask (j + 1) r

def refuteEach (w : Way) (a : Atom × Bool) : List Item → List (List Nat) → Bool
  | [], _ => true
  | it :: r, c :: cs => refutes (evalAll w.x c (setFlag w.x .nil it.flag false)) a && refuteEach w a r cs
  | _, [] => false

/-- The candidates (after the head) of which the atom is the greatest. -/
def maxOf (w : Way) (K : Know) (v : Vals) (t n : Nat) (T : Trie (List Nat)) (a : Atom) : Option (List Nat) :=
  match norm (look v a) with
  | [⟨.n i, 0, len⟩] =>
    match T.get i with
    | some l => if w.g.bits ≤ len then some l else none
    | none => ((List.range' t n).find? fun u => isCand w K u (look v a)).map ([·])
  | l => ((List.range' t n).find? fun u => isCand w K u l).map ([·])

def maxTree (w : Way) (K : Know) (v : Vals) (t n : Nat) : List Nat → Trie (List Nat) → Trie (List Nat)
  | [], T => T
  | i :: r, T =>
    match w.x.defs.get i with
    | some (.op .mux (.n c) x y) =>
      match w.x.defs.get c with
      | some (.op .ltu a b _) =>
        match maxOf w K v t n T a, maxOf w K v t n T b with
        | some la, some lb =>
          if sameSlices (norm (look v x)) (norm (look v b)) && sameSlices (norm (look v y)) (norm (look v a)) then
            maxTree w K v t n r (T.set i (la ++ lb))
          else maxTree w K v t n r T
        | _, _ => maxTree w K v t n r T
      | _ => maxTree w K v t n r T
    | _ => maxTree w K v t n r T

/-- By the assumption the atom is below `q`, and it is the greatest of candidates among which is `t`. -/
def topOk (w : Way) (K : Know) (x : Vals) (T : Trie (List Nat)) (a : Atom × Bool) (q t : Nat) (f : Flag) (top : Atom) (cone : List Nat) : Bool :=
  (maxOf w K x 0 (K.ahead + 64) T top).any (·.contains t) && Nat.blt f.bit 64 &&
    ((w.x.defs.get f.node).bind (threshold w.g.bits q f) == some top) && refutes (evalAll w.x cone (setFlag w.x .nil f false)) a

def setForms (T : Trie Form) : List (Nat × Form) → Trie Form
  | [] => T
  | c :: r => (setForms T r).set c.1 c.2

def newFlags (w : Way) : Nat → List Item → List (Nat × Nat × Bool)
  | _, [] => []
  | t, it :: r =>
    if !w.g.known && isLazy w.x it.flag.node && Nat.beq it.flag.bit 0 && w.leaf.shown.contains (it.flag.node, t, it.flag.neg) then
      (it.flag.node, t, it.flag.neg) :: newFlags w (t + 1) r
    else newFlags w (t + 1) r

/-- Applies the method: the number of accepted candidates as a form, the forms of further nodes and the loads that are justified. -/
def gather (w : Way) (K : Know) (s : Store) (items : List Item) (v : Nat) : Method → Option (Form × List (Nat × Form) × List Nat)
  | .cases pre cone counts tables =>
    if itemsOk w K K.ahead items && cases w (fun x got =>
        let x := evalAll w.x cone x
        lanesAre w.g.entry x s 0 got && counts.all (countOk K x v got.length) && tables.all (tableOk w x)) items (evalAll w.x pre .nil) []
    then some (var v, counts, tables) else none
  | .press mask cone lanes counts =>
    if itemsOk w K K.ahead items && isMask w items cone mask && pressLanes w s items mask 0 lanes &&
      counts.all (fun c => match w.x.defs.get c with | some (.op .popcnt a _ _) => isMask w items cone a | _ => false)
    then some (var v, counts.map (·, var v), []) else none
  | .all j pre cones =>
    match w.asm K j with
    | some a =>
      if itemsOk w K K.ahead items && refuteEach w a items cones && lanesAre w.g.entry (evalAll w.x pre .nil) s 0 (items.map (·.val))
      then some (cst items.length, [], []) else none
    | none => none
  | .most j tree pre tops =>
    match w.asm K j, w.g.rule with
    | some a, .below q =>
      let x := evalAll w.x pre .nil
      let T := maxTree w K x 0 (K.ahead + 64) tree .nil
      if (List.range' K.ahead items.length).all (fun t => tops.any fun e => topOk w K x T a q t e.1 e.2.1 e.2.2) &&
        (items.zipIdx.all fun e => valueOk w K (K.ahead + e.2) e.1.val) && lanesAre w.g.entry x s 0 (items.map (·.val))
      then some (cst items.length, [], []) else none
    | _, _ => none

def Method.counted : Method → Bool
  | .cases .. | .press .. => true
  | _ => false

def addSrc (T : Trie (Nat × Nat)) (i o size : Nat) : Nat → Trie (Nat × Nat)
  | 0 => T
  | n + 1 => (addSrc T i o size n).set (i + n) (o + 64 * n, 8 * min 8 (size - 8 * n))

def isLoad (w : Way) (l : Load) : Bool :=
  l.tab.isNone && Nat.blt l.size 256 && (w.x.defs.get l.first).any (·.same (.app l.size [l.addr] ((l.size + 7) / 8)))

def picks (w : Way) (K : Know) (D : Form) (front cone : List Nat) (c x y : Atom) (s : Int) (want : Form) : Bool :=
  match const? (look (evalAll w.x cone (frontVals w K D s front)) c) with
  | some u => (K.form (if u = 0 then y else x)).any (same64 want)
  | none => false

def narrow (s : Span) (lt eq gt : Bool) : Span :=
  (if lt && decide (s.1 < 0) then s.1 else if eq then max s.1 0 else max s.1 1,
   if gt && decide (0 < s.2) then s.2 else if eq then min s.2 0 else min s.2 (-1))

def act (w : Way) (K : Know) : Act → Option Know
  | .lin i hints => ((w.x.defs.get i).bind (linStmt K hints)).map fun f => { K with forms := K.forms.set i f }
  | .load j d =>
    match w.R.loads[j]? with
    | some l =>
      if isLoad w l && (K.form l.addr).any (same64 (fadd (fsub (var 2) w.h.left) (cst d))) &&
          K.within w.h.left ((d : Int) + l.size - w.g.over) (2 ^ 64) then
        some { K with src := addSrc K.src l.first (8 * d) l.size ((l.size + 7) / 8), seen := j :: K.seen }
      else none
    | none => none
  | .back j =>
    match w.R.loads[j]? with
    | some l =>
      if isLoad w l && (K.form l.addr).any (same64 (var 3)) && Nat.beq l.size 8 && !w.g.a64 then
        some { K with forms := K.forms.set l.first (var 4), seen := j :: K.seen }
      else none
    | none => none
  | .group items how v j =>
    match w.R.stores[j]? with
    | none => none
    | some s =>
      let n := items.length
      if Nat.ble (w.g.entry * n) s.size && K.within (fmul 8 w.h.left) (w.g.stride * (K.ahead + n)) (2 ^ 70) &&
          (!how.counted || (Nat.ble 7 v && w.leaf.defs[v - 7]? == some (.pop K.ahead n))) then
        match gather w K s items v how with
        | some (p, counts, seen) =>
          some { K with forms := setForms K.forms counts, iv := if how.counted then K.iv.set v (0, n) else K.iv,
                        ahead := K.ahead + n, ready := K.ready ++ [(n, p, s)], seen := seen ++ K.seen,
                        flags := if how.counted then newFlags w K.ahead items ++ K.flags else K.flags }
        | none => none
      else none
  | .commit c =>
    match K.todo, K.ready with
    | s :: todo, (n, p, s') :: ready =>
      if decide (s = s') && K.pos.any (same c) && (K.form s.addr).any (same64 (fadd (var 1) (fmul w.g.entry c))) &&
          K.within (fmul w.g.entry c) 0 ((w.g.room : Int) - s.size) then
        some { K with pos := K.pos.map (fadd p), t := K.t + n, todo, ready }
      else none
    | _, _ => none
  | .show i t cone =>
    if w.g.known && isCand w K t (look (evalAll w.x cone .nil) (.n i)) && w.leaf.shown.contains (i, t, false) &&
        K.within (fmul 8 w.h.left) (w.g.stride * (t + 1)) (2 ^ 70) then
      some { K with flags := (i, t, false) :: K.flags }
    else none
  | .junk c d =>
    match K.todo with
    | [] => none
    | s :: todo =>
      if K.pos.any (same c) && (K.form s.addr).any (same64 (fadd (var 1) (fadd (fmul w.g.entry c) d))) &&
          K.within d 0 (2 ^ 64) && K.within (fadd (fmul w.g.entry c) d) 0 ((w.g.room : Int) - s.size) then
        some { K with todo }
      else none
  | .refine j D front cone lt eq gt v a c0 s =>
    match w.asm K j, K.range D with
    | some x, some r =>
      let no (u : Int) := refutes (evalAll w.x cone (frontVals w K D u front)) x
      let r := narrow r lt eq gt
      if (lt || no (-1)) && (eq || no 0) && (gt || no 1) && same D (fadd (fmul a v) (cst c0)) &&
          (if 0 < a then decide (a * (s.1 - 1) + c0 < r.1) && decide (r.2 < a * (s.2 + 1) + c0)
           else decide (a < 0) && decide (r.2 < a * (s.1 - 1) + c0) && decide (a * (s.2 + 1) + c0 < r.1)) then
        some { K with facts := (v, s) :: K.facts }
      else none
    | _, _ => none
  | .clamp i D front cone c q a delta top v =>
    match w.x.defs.get i, K.range c with
    | some (.op .mux cc x y), some r =>
      let low := fadd (fmul a c) q
      let high := fadd (cst (a * top)) q
      if K.pos.any (same c) && decide (0 < delta) && decide (256 ≤ top) && same D (fmul delta (fsub c (cst top))) &&
          picks w K D front cone cc x y (-1) low && picks w K D front cone cc x y 1 high &&
          (picks w K D front cone cc x y 0 low || picks w K D front cone cc x y 0 high) &&
          Nat.ble 7 v && w.leaf.defs[v - 7]? == some (.clamp c top) && Nat.ble c.length v then
        some { K with forms := K.forms.set i (fadd (fmul a (var v)) q), iv := K.iv.set v (min r.1 top, min r.2 top),
                      pos := var v :: K.pos }
      else none
    | _, _ => none

/-! ### The end of a way -/

def kept (g : Shape) : List Loc := g.sig.saved ++ g.sig.fixed

def valSV : Val → SV
  | .c v => .c v
  | .ptr b o => .p b o
  | _ => .poison

def done (w : Way) (K : Know) : Bool :=
  K.todo.isEmpty && (List.range w.R.loads.length).all K.seen.contains && (kept w.g).all (fun l => (w.R.regs.get l).isNone) &&
  (!w.g.timed || (w.leaf.shown.all K.flags.contains && w.R.leaks.all (·.isPub (w.pub w.leaf.shown))))

def put (f k c : Form) : Form := fadd (f.take 5) (fadd (fmul (f.getD 5 0) k) (fmul (f.getD 6 0) c))

def Know.equal (K : Know) (f g : Form) : Bool := same64 f g || K.within (fsub f g) 0 0

def regsAre (w : Way) (K : Know) (k c : Form) : List (Loc × Form) → List (List (Form × Form)) → Bool
  | [], _ => true
  | (l, f) :: r, hs =>
    Nat.ble f.length 7 && ((w.R.regs.get l).bind (svForm K (hs.headD []))).any (K.equal (put f k c)) && regsAre w K k c r hs.tail

def acts (w : Way) (heads : List Head) : Acts → Know → Bool
  | .act a r, K =>
    match act w K a with
    | some K => acts w heads r K
    | none => false
  | .split f a l r, K =>
    match K.range f with
    | some s => acts w heads l { K with facts := (f, s.1, a) :: K.facts } && acts w heads r { K with facts := (f, a + 1, s.2) :: K.facts }
    | none => false
  | .dead f, K =>
    match K.range f with
    | some s => decide (s.2 < s.1)
    | none => false
  | .goto j k c hints, K =>
    match heads[j]? with
    | some h =>
      done w K && w.R.rip == .code h.pc && h.fixed.all (fun e => w.R.regs.get e.1 == some (valSV e.2)) &&
      regsAre w K k c h.lin hints && K.pos.any (same c) && K.within k h.k.1 h.k.2 && K.within c h.c.1 h.c.2 &&
      K.within (fsub (fmul 8 w.h.left) (fadd (fmul 8 (fadd (fmul h.m k) (cst h.r))) (cst (w.g.stride * K.t)))) 0 0 &&
      (Nat.blt 0 K.t || Nat.blt h.rank w.h.rank)
    | none => false
  | .exit c hints, K =>
    done w K && (svForm K [] w.R.rip).any (same64 (var 4)) &&
    ((w.R.regs.get w.g.sig.sp).bind (svForm K [])).any (same64 (fadd (var 3) (cst (if w.g.a64 then 0 else 8)))) &&
    (w.g.a64 || w.R.regs.get Loc.mxcsr == some (.c 0x1fbf)) &&
    ((w.R.regs.get w.g.sig.value).bind (svForm K hints)).any (same64 c) && K.pos.any (same c) && K.within c 0 256 &&
    (K.within c 256 256 || K.within (fsub (fmul 8 w.h.left) (cst (w.g.stride * K.t))) 0 0)

/-! ### Heads -/

def top : Int := 2 ^ 64 - 2 ^ 15

def inputs : Nat → List (Loc × Form) → Trie SV → Trie SV
  | _, [], T => T
  | i, e :: r, T => inputs (i + 1) r (T.set e.1 (.n i))

def fixedRegs : List (Loc × Val) → Trie SV
  | [] => .nil
  | e :: r => (fixedRegs r).set e.1 (valSV e.2)

def Head.run (h : Head) : Run := ⟨inputs 0 h.lin (fixedRegs h.fixed), .code h.pc, [], [], [], []⟩

def linForms : Nat → List (Loc × Form) → Trie Form
  | _, [] => .nil
  | i, e :: r => (linForms (i + 1) r).set i e.2

def Head.know (h : Head) (R : Run) : Know where
  forms := linForms 0 h.lin
  iv := (((((Trie.nil.set 0 (1, 1)).set 1 (0, top)).set 2 (0, top)).set 3 (0, top)).set 5 h.k).set 6 h.c
  facts := [(fsub (var 2) h.left, 0, top)]
  src := .nil
  pos := [var 6]
  t := 0
  ahead := 0
  ready := []
  todo := R.stores.reverse
  seen := []
  flags := []

def bare : Contract := ⟨0, [], [], [], [], .any, []⟩

def cfgOf (p : Program) (code : Trie Instr) : Cfg :=
  ⟨p, bare, p.data.length, code, bare.all p, dataAligns 0 p.data, .nil, 0, 0, 0, index p.data.length (bare.all p)⟩

def plainBody : List (Nat × Stmt) → Bool
  | [] => true
  | (_, .assert _) :: _ => false
  | _ :: r => plainBody r

def leavesOk (f : Run → Leaf → Bool) : List Run → List Leaf → Bool
  | [], [] => true
  | R :: r, l :: s => f R l && leavesOk f r s
  | _, _ => false

def Head.tidy (h : Head) : Bool :=
  (h.fixed.all fun e => Nat.blt e.1 Loc.count) && (h.lin.all fun e => Nat.blt e.1 Loc.count && Nat.ble e.2.length 7) && decide (0 ≤ h.k.1) &&
    decide (0 ≤ h.c.1)

/-- The check of all ways from a head. -/
def headOk (g : Shape) (c : Cfg) (m : SMem) (heads : List Head) (h : Head) (pl : Plan) (ls : List Leaf) : Bool :=
  match explore c m pl h.run (Bld.init h.lin.length) with
  | some (Rs, B) =>
    h.tidy && plainBody B.rev && wfBody h.lin.length B.body &&
    leavesOk (fun R l => acts ⟨g, ⟨c, m, defsOf B.rev⟩, h, R, l, B.rev.reverse.map (·.1)⟩ heads l.acts (h.know R)) Rs ls
  | none => false

/-- The head of a call for `b` blocks. -/
def start (g : Shape) (entry b rank : Nat) : Head where
  pc := entry
  fixed := (if g.a64 then [] else [(Loc.mxcsr, .c 0x1fbf)]) ++ if g.blocks = 0 then [] else [(g.sig.arg 2, .c (BitVec.ofNat 64 b))]
  lin := [(g.sig.arg 0, var 1), (g.sig.arg 1, fsub (var 2) (cst (g.block * b))), (g.sig.arg (if g.blocks = 0 then 2 else 3), var 6),
    (g.sig.sp, var 3)] ++ if g.a64 then [(A64.link, var 4)] else []
  m := 0
  r := g.block * b
  k := (0, 0)
  c := (0, 255)
  rank := rank

def Shape.tidy (g : Shape) : Bool :=
  Nat.blt 0 g.stride && Nat.ble g.bits g.stride && Nat.blt g.bits 63 && (g.entry == 1 || g.entry == 2 || g.entry == 4) &&
  Nat.ble (g.block * max 1 g.blocks + g.over) (2 ^ 14) && Nat.ble g.room (2 ^ 14) && Nat.beq (8 * g.block % g.stride) 0 &&
  Nat.blt g.blocks (2 ^ 14)

end PQ.Sample
