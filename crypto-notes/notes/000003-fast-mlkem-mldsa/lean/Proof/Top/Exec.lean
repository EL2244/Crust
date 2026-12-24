import Proof.Top.Calm
import Proof.Top.Serves
import Isa.Sym.Trie
/-! # Symbolic execution of a C function (not trusted; proved sound in `Sound`) -/
namespace PQ.Top
open NistP.Edge
open Isa.Sym (Trie)

/-! ## Strings -/

def Piece.front (k : Nat) : Piece → Piece
  | .const v _ => .const (v % 256 ^ k) k
  | .seg s => .seg ⟨s.a, s.lo, k⟩
  | .junk _ => .junk k
  | .any _ => .any k
  | .link v lo _ => .link v lo k

def Piece.back (k : Nat) : Piece → Piece
  | .const v n => .const (v >>> (8 * k)) (n - k)
  | .seg s => .seg ⟨s.a, s.lo + k, s.n - k⟩
  | .junk n => .junk (n - k)
  | .any n => .any (n - k)
  | .link v lo n => .link v (lo + k) (n - k)

def Str.front : Str → Nat → Str
  | [], _ => []
  | p :: r, k => bif Nat.beq k 0 then [] else bif Nat.ble p.len k then p :: Str.front r (k - p.len) else [p.front k]

def Str.back : Str → Nat → Str
  | [], _ => []
  | p :: r, k => bif Nat.beq k 0 then p :: r else bif Nat.ble p.len k then Str.back r (k - p.len) else p.back k :: r

def Piece.join : Piece → Piece → Option Piece
  | .const v n, .const w m => some (.const (v % 256 ^ n + 256 ^ n * w) (n + m))
  | .seg s, .seg t => bif Nat.beq s.a t.a && Nat.beq (s.lo + s.n) t.lo then some (.seg ⟨s.a, s.lo, s.n + t.n⟩) else none
  | .junk n, .junk m => some (.junk (n + m))
  | .any n, .any m => some (.any (n + m))
  | _, _ => none

def cons (p : Piece) : Str → Str
  | [] => [p]
  | q :: r => match p.join q with
    | some j => j :: r
    | none => p :: q :: r

/-- Concatenation, with adjacent pieces merged. -/
def app : Str → Str → Str
  | [], r => r
  | p :: l, r => cons p (app l r)

def Str.mid (l : Str) (o n : Nat) : Str := (l.back o).front n
def Str.splice (l : Str) (o : Nat) (x : Str) : Str := app (l.front o) (app x (l.back (o + x.len)))
def Str.put : Str → Nat → Str → Str
  | [], _, x => app x []
  | p :: r, o, x => bif Nat.blt p.len o then p :: Str.put r (o - p.len) x else Str.splice (p :: r) o x

def Piece.data : Piece → Bool
  | .const .. | .seg _ => true
  | _ => false
def Piece.plain : Piece → Bool
  | .any _ | .link .. => false
  | _ => true
def Piece.spoil (p : Piece) : Piece := bif p.plain then .junk p.len else .any p.len
def Str.spoil : Str → Str
  | [] => []
  | p :: r => cons p.spoil (Str.spoil r)

/-- The first `n` bytes of a number, padded with zeros. -/
def fit (l : Str) (n : Nat) : Str := (app l [.const 0 n]).front n

/-! ## States -/

inductive V where
  | k (n : Nat) | sym (l : Str) | ptr (p : Place) | far (a : Nat) | fn (f : String) | void | top
  deriving DecidableEq, Repr, Inhabited

structure Obj where
  align : Nat
  out : Bool
  size : Nat
  l : Str
  deriving DecidableEq, Repr, Inhabited

/-- Object `j` is argument `j` for `j < nArg`, and otherwise a local object. -/
structure S where
  vars : List V
  objs : Trie Obj
  top : Nat
  next : Nat
  clock : Nat
  /-- The arguments that may have been written. -/
  dirty : List Nat
  deriving Inhabited

inductive Out where
  | ok (v : V) | brk | cont | ret (v : V)
  deriving Repr, Inhabited

/-- A state after a join: what differs from the state before. New strings are numbered in the order value, variables, objects. -/
structure Hint where
  res : V
  vars : List (Nat × V)
  objs : List (Nat × Str)
  count : Nat
  /-- For loops: the iterations before the invariant holds, or between two points at which it holds. -/
  turns : Nat := 0
  /-- Only the leaves with the value `res` are joined. -/
  only : Bool := false
  dirty : List Nat := []
  deriving Repr, Inhabited

abbrev K := Out → S → Tree

inductive Site where
  | branch (a b : Code) | call (f : String) | loop (body : Code) | again
  deriving Inhabited

structure Env where
  globs : Trie Obj
  nArg : Nat
  pick : String → List Nat → Option (List Nat)
  sig : List Nat → Sig
  strict : List Nat → Bool
  most : Nat
  /-- Execution fails where a loop without a hint takes more iterations. -/
  trips : Nat
  /-- The last argument runs the code at the site from a state; only the search for hints uses it. -/
  hint : Site → S → (S → K → Tree) → Option Hint

def tick (s : S) (x : Nat) : S := { s with clock := (1000003 * s.clock + x) % 1099511627689 }

def num : Str → V
  | [.const v n] => .k (v % 256 ^ n)
  | l => .sym l

def V.str : V → Option Str
  | .k n => bif Nat.blt n 18446744073709551616 then some [.const n 8] else none
  | .sym l => some l
  | _ => none

def objOf (E : Env) (s : S) : Ref → Option Obj
  | .arg j => bif Nat.blt j E.nArg then s.objs.get j else none
  | .glob g => E.globs.get g
  | .loc i => bif Nat.blt (E.nArg + i) s.top then s.objs.get (E.nArg + i) else none

def slot (E : Env) : Ref → Nat
  | .arg j => j
  | .loc i => E.nArg + i
  | .glob _ => 0

def reach : Option Ix → Nat
  | none => 0
  | some x => x.scale * x.most

/-- `n` bytes at `p`, aligned to `al`, may be read. -/
def access (E : Env) (s : S) (p : Place) (n al : Nat) : Option Obj :=
  match objOf E s p.r with
  | some o => bif Nat.blt 0 o.size && Nat.ble p.lo p.off && Nat.ble (p.off + reach p.ix + n) p.hi && Nat.ble p.hi o.size &&
      (Nat.beq al 1 || p.ix.isNone && Nat.beq (o.align % al) 0 && Nat.beq (p.off % al) 0) then some o else none
  | none => none

def write (E : Env) (s : S) (p : Place) (o : Obj) (x : Str) : S :=
  { s with objs := s.objs.set (slot E p.r) { o with l := o.l.put p.off x }
           dirty := match p.r with
             | .arg j => bif s.dirty.elem j then s.dirty else j :: s.dirty
             | _ => s.dirty }

def writable (p : Place) (o : Obj) : Bool := o.out && p.ix.isNone && match p.r with | .glob _ => false | _ => true

/-- A pointer may be stored in a local object that is not older than the object it points to. -/
def older : Ref → Link → Bool
  | .loc i, .near ⟨.loc j, _, _, _, _, _⟩ => Nat.ble j i
  | .loc _, _ => true
  | _, _ => false

/-- The two ranges are disjoint; used where at least one of the objects may be written. -/
def apart (p : Place) (n : Nat) (q : Place) (k : Nat) : Bool :=
  decide (p.r ≠ q.r) || Nat.ble (p.off + reach p.ix + n) q.off || Nat.ble (q.off + reach q.ix + k) p.off

def total (o : Op) (t : Ty) (b : V) : Bool :=
  match o with
  | .and | .or | .xor | .lt | .le | .gt | .ge | .eq | .ne => true
  | .add | .sub | .mul => t.wraps && Nat.ble t.bits 64
  | .shr => Nat.ble t.bits 64 && match b with | .k n => Nat.blt n t.bits | _ => false
  | .shl => t.wraps && Nat.ble t.bits 64 && match b with | .k n => Nat.blt n t.bits | _ => false
  | _ => false

def fresh (s : S) : V × S := (.sym [.seg ⟨s.next, 0, 8⟩], { s with next := s.next + 1 })

def bin (o : Op) (t : Ty) (a b : V) (s : S) (k : V → S → Tree) : Tree :=
  match a, b with
  | .k x, .k y => match o.eval t x y with
    | some r => k (.k r) s
    | none => .stuck 1
  | _, _ => match a.str, b.str with
    | some x, some y => bif total o t b then .bin o t x y (k (fresh s).1 (fresh s).2) else .stuck 2
    | _, _ => .stuck 3

/-- The number is non-negative in the type, so its bytes are its value. -/
def small (t : Ty) (l : Str) : Bool := !t.signed || Nat.blt (8 * l.len) t.bits

def cast (f t : Ty) (a : V) (s : S) (k : V → S → Tree) : Tree :=
  match a with
  | .k x => k (.k (t.pat (f.val x))) s
  | .sym l => bif small f l && Nat.ble (8 * l.len) t.bits then k a s
    else bif Nat.ble t.bits 64 then .cast f t l (k (fresh s).1 (fresh s).2) else .stuck 4
  | _ => .stuck 5

def step (E : Env) (size : Int) (t : Ty) (p i : V) (s : S) (k : V → S → Tree) : Tree :=
  match p, i with
  | .ptr p, .k n =>
    let o := p.off + size * t.val n
    if p.lo ≤ o ∧ o + reach p.ix ≤ p.hi ∧ (access E s p 0 1).isSome then k (.ptr { p with off := o.toNat }) s else .stuck 6
  | .ptr p, .sym [.seg x] =>
    let q := { p with ix := some ⟨x, size.toNat, E.most⟩ }
    bif p.ix.isNone && small t [.seg x] && (decide (0 ≤ size) && Nat.blt 0 x.n) && (access E s q 0 1).isSome then .upTo x E.most (k (.ptr q) s) else .stuck 7
  | _, _ => .stuck 8

def load (E : Env) (n : Nat) (p : V) (s : S) : Option V :=
  match p with
  | .ptr p => match access E s p n n with
    | some o => bif p.ix.isNone then
        match o.l.mid p.off n with
        | [.link (.near q) 0 8] => some (.ptr q)
        | [.link (.far a) 0 8] => some (.far a)
        | l => bif l.all Piece.data && Nat.ble n 8 then some (num l) else none
      else none
    | none => none
  | _ => none

def stored (r : Ref) (n : Nat) : V → Option Str
  | .k x => some [.const (x % 256 ^ n) n]
  | .sym l => some (fit l n)
  | .ptr q => bif Nat.beq n 8 && older r (.near q) then some [.link (.near q) 0 8] else none
  | .far a => bif Nat.beq n 8 && older r (.far a) then some [.link (.far a) 0 8] else none
  | _ => none

def store (E : Env) (n : Nat) (p v : V) (s : S) : Option S :=
  match p with
  | .ptr p => match access E s p n n, stored p.r n v with
    | some o, some x => bif writable p o then some (write E s p o x) else none
    | _, _ => none
  | _ => none

def copy (E : Env) (over : Bool) (d f n : V) (s : S) : Option S :=
  match d, f, n with
  | .ptr d, .ptr f, .k n => match access E s d n 1, access E s f n 1 with
    | some o, some o' =>
      let x := o'.l.mid f.off n
      bif writable d o && f.ix.isNone && (over || apart d n f n) && x.all Piece.plain then some (write E s d o x) else none
    | _, _ => none
  | _, _, _ => none

def fill (E : Env) (d v n : V) (s : S) : Option S :=
  match d, v, n with
  | .ptr d, .k 0, .k n => match access E s d n 1 with
    | some o => bif writable d o then some (write E s d o [.const 0 n]) else none
    | none => none
  | _, _, _ => none

def separate (E : Env) (p n q k : V) (s : S) : Bool :=
  match p, n, q, k with
  | .ptr p, .k n, .ptr q, .k k => match access E s p n 1, access E s q k 1 with
    | some o, some _ => writable p o && apart p n q k
    | _, _ => false
  | _, _, _, _ => false

def setVar (s : S) (x : Nat) (v : V) : Option S := bif Nat.blt x s.vars.length then some { s with vars := s.vars.set x v } else none

/-- The value after the lifetime of the objects from number `b` on has ended. -/
def V.outlive (E : Env) (b : Nat) (v : V) : V :=
  match v with
  | .ptr ⟨.loc i, _, _, _, _, _⟩ => bif Nat.blt (E.nArg + i) b then v else .void
  | _ => v

def Out.outlive (E : Env) (b : Nat) : Out → Out
  | .ok v => .ok (v.outlive E b)
  | .ret v => .ret (v.outlive E b)
  | o => o

/-! ## Calls by signature -/

structure Area where
  p : Place
  n : Nat
  written : Bool

def Place.plus (p : Place) (n : Nat) : Place := { p with off := p.off + n }

def inputs (o : Obj) (p : Place) (size : Nat) (ok : Piece → Bool) : List Span → Option (List In)
  | [] => some []
  | x :: r =>
    let l := o.l.mid (p.off + x.1) (x.2 - x.1)
    bif Nat.ble x.1 x.2 && Nat.ble x.2 size && l.all ok then (inputs o p size ok r).map (.part l none (x.2 - x.1) :: ·) else none

/-- Assembly may access the whole object. -/
def accessBy (E : Env) (s : S) (strict : Bool) (p : Place) (n al : Nat) : Option Obj :=
  bif strict then access E s p n al else
    match objOf E s p.r with
    | some o => access E s { p with lo := 0, hi := o.size } n al
    | none => none

def readable (strict : Bool) : Piece → Bool := bif strict then Piece.data else Piece.plain

/-- The memory that the `n` pointers in the object point to. -/
def behind (E : Env) (s : S) (o : Obj) (x : Span) (strict : Bool) : Nat → Nat → Option (List In × List Area)
  | 0, _ => some ([], [])
  | n + 1, at' => match o.l.mid at' 8 with
    | [.link (.near q) 0 8] => match accessBy E s strict (q.plus x.1) (x.2 - x.1) 1, behind E s o x strict n (at' + 8) with
      | some o', some r =>
        let l := o'.l.mid (q.off + x.1) (reach q.ix + (x.2 - x.1))
        bif l.all (readable strict) then some (.part l q.ix (x.2 - x.1) :: r.1, ⟨q.plus x.1, x.2 - x.1, false⟩ :: r.2) else none
      | _, _ => none
    | _ => none

/-- The same, for pointers at the start of a string. -/
def behindIn (E : Env) (s : S) (x : Span) (strict : Bool) : Nat → Str → Option (List In × List Area)
  | 0, _ => some ([], [])
  | n + 1, t => match t.front 8 with
    | [.link (.near q) 0 8] => match accessBy E s strict (q.plus x.1) (x.2 - x.1) 1, behindIn E s x strict n (t.back 8) with
      | some o', some r =>
        let l := o'.l.mid (q.off + x.1) (reach q.ix + (x.2 - x.1))
        bif l.all (readable strict) then some (.part l q.ix (x.2 - x.1) :: r.1, ⟨q.plus x.1, x.2 - x.1, false⟩ :: r.2) else none
      | _, _ => none
    | _ => none

def takes (E : Env) (s : S) (strict : Bool) : Param → V → Option (List In × List Area)
  | .word _, v@(.k _) | .word _, v@(.sym _) => v.str.map fun l => ([.part (fit l 8) none 8], [])
  | .const c, .k n => bif Nat.beq n c then some ([], []) else none
  | .buffer size al ins outs junk _, .ptr p => match accessBy E s strict p size al with
    | some o => bif p.ix.isNone && (!strict || (o.l.mid p.off size).all Piece.plain) && ((outs ++ junk).isEmpty || writable p o) && (outs ++ junk).all fun x => Nat.ble x.1 x.2 && Nat.ble x.2 size then
        (inputs o p size (readable strict) ins).map (·, [⟨p, size, !(outs ++ junk).isEmpty⟩]) else none
    | none => none
  | .pointers size al ins _ first n x, .ptr p => match accessBy E s strict p size al with
    | some o => bif p.ix.isNone && Nat.ble (first + 8 * n) size then
        match inputs o p size (readable strict) ins, behindIn E s x strict n (o.l.back (p.off + first)) with
        | some i, some r => some (i ++ r.1, ⟨p, size, false⟩ :: r.2)
        | _, _ => none
      else none
    | none => none
  | a, .far i => bif isFree a then some ([.whole i], []) else none
  | _, _ => none

def takeAll (E : Env) (s : S) (strict : Bool) : List Param → List V → Option (List In × List Area)
  | [], [] => some ([], [])
  | a :: l, v :: r => match takes E s strict a v, takeAll E s strict l r with
    | some x, some y => some (x.1 ++ y.1, x.2 ++ y.2)
    | _, _ => none
  | _, _ => none

def allApart : List Area → Bool
  | [] => true
  | a :: r => r.all (fun b => !(a.written || b.written) || apart a.p a.n b.p b.n) && allApart r

def change (E : Env) (s : S) (p : Place) (f : Obj → Str) : S :=
  match objOf E s p.r with
  | some o => write E s p o (f o)
  | none => s

def spoilAll (E : Env) : List Param → List V → S → S
  | .buffer _ _ _ outs junk _ :: l, .ptr p :: r, s =>
    spoilAll E l r ((outs ++ junk).foldl (fun s x => change E s (p.plus x.1) fun o => (o.l.mid (p.off + x.1) (x.2 - x.1)).spoil) s)
  | _ :: l, _ :: r, s => spoilAll E l r s
  | _, _, s => s

def giveAll (E : Env) : List Param → List V → S → S
  | .buffer _ _ _ outs _ _ :: l, .ptr p :: r, s =>
    giveAll E l r (outs.foldl (fun s x =>
      { change E s (p.plus x.1) fun _ => [.seg ⟨s.next, 0, x.2 - x.1⟩] with next := s.next + 1 }) s)
  | _ :: l, _ :: r, s => giveAll E l r s
  | _, _, s => s

def bySig (E : Env) (tag : List Nat) (args : List V) (s : S) (k : V → S → Tree) : Tree :=
  let g := E.sig tag
  match takeAll E s (E.strict tag) g.params args with
  | some x => bif allApart x.2 then
      let s := giveAll E g.params args (spoilAll E g.params args s)
      .call tag x.1 (bif g.status then k (fresh s).1 (fresh s).2 else k .void s)
    else .stuck 9
  | none => .stuck (100 + (g.params.zip args).findIdx fun x => (takes E s (E.strict tag) x.1 x.2).isNone)

/-! ## Joins -/

def Seg.below (b : Nat) (s : Seg) : Bool := Nat.blt s.a b
def Place.below (b : Nat) (p : Place) : Bool := match p.ix with | some x => x.s.below b | none => true
def Piece.below (b : Nat) : Piece → Bool
  | .seg s => s.below b
  | .link (.near p) _ _ => p.below b
  | _ => true
def V.below (b : Nat) : V → Bool
  | .sym l => l.all (·.below b)
  | .ptr p => p.below b
  | _ => true

def isNew (base : Nat) (acc : List Str) : Piece → Bool
  | .seg s => Nat.beq s.a (base + acc.length) && Nat.beq s.lo 0
  | _ => false

/-- The string `src` is an instance of the first; `acc` collects the values of the new strings, last first. -/
def coverStr (base : Nat) : Str → Str → List Str → Option (List Str)
  | [], _, acc => some acc
  | p :: r, src, acc =>
    let x := src.front p.len
    bif isNew base acc p then (bif x.all Piece.data then coverStr base r (src.back p.len) (x :: acc) else none)
    else bif (match p with
      | .junk _ => x.all Piece.plain
      | .any _ => true
      | _ => decide (x = [p]) && p.below base) then coverStr base r (src.back p.len) acc else none

def coverV (base : Nat) (t v : V) (acc : List Str) : Option (List Str) :=
  match t with
  | .top => some acc
  | .sym [p] => bif isNew base acc p && Nat.beq p.len 8 then v.str.map (fit · 8 :: acc)
    else bif decide (v = t) && t.below base then some acc else none
  | _ => bif decide (v = t) && t.below base then some acc else none

def coverVars (base : Nat) : List V → List V → List Str → Option (List Str)
  | [], [], acc => some acc
  | t :: l, v :: r, acc => (coverV base t v acc).bind (coverVars base l r)
  | _, _, _ => none

def coverObjs (base : Nat) (t s : Trie Obj) : Nat → Nat → List Str → Option (List Str)
  | 0, _, acc => some acc
  | n + 1, j, acc => match t.get j, s.get j with
    | some a, some b => bif Nat.beq a.align b.align && a.out == b.out && Nat.beq a.size b.size && Nat.beq a.l.len a.size then
        (coverStr base a.l b.l acc).bind (coverObjs base t s n (j + 1)) else none
    | _, _ => none

def Hint.state (h : Hint) (s : S) : S :=
  { tick s 7 with
    vars := h.vars.foldl (fun l x => l.set x.1 x.2) s.vars
    objs := h.objs.foldl (fun t x => match t.get x.1 with | some o => t.set x.1 { o with l := x.2 } | none => t) s.objs
    next := s.next + h.count
    dirty := h.dirty }

/-- The leaf that says how `(v, s)` is an instance of `(res, t)`. -/
def cover (code base : Nat) (res : V) (t : S) (v : V) (s : S) : Tree :=
  match ((coverV base res v []).bind (coverVars base t.vars s.vars)).bind (coverObjs base t.objs s.objs t.top 0) with
  | some acc => bif Nat.beq t.top s.top && Nat.beq t.next (base + acc.length) && s.dirty.all (t.dirty.elem ·) then .leaf code acc.reverse else .stuck 11
  | none => .stuck 12

/-- Executes `run`, and joins its leaves if there is a hint. -/
def joined (E : Env) (site : Site) (s : S) (run : S → K → Tree) (k : K) : Tree :=
  match E.hint site s run with
  | none => run (tick s 1) k
  | some h => bif h.only then
      .most (s.clock + 1) (run (tick s 1) fun o s' => match o with
        | .ok v => bif decide (v = h.res) then cover (s.clock + 1) s.next h.res (h.state s) v s'
          else let x := k o s'; bif x.avoids (s.clock + 1) then x else .stuck 42
        | _ => .stuck 13) (k (.ok h.res) (h.state s))
    else .sub (run (tick s 1) fun o s' => match o with
      | .ok v => cover 0 s.next h.res (h.state s) v s'
      | _ => .stuck 13) (k (.ok h.res) (h.state s))

def truth (c : V) (s : S) (yes no : S → Tree) : Tree :=
  match c with
  | .k n => bif Nat.beq n 0 then no s else yes s
  | .ptr _ | .far _ | .fn _ => yes s
  | .sym l => .test l (yes (tick s 2)) (no (tick s 3))
  | _ => .stuck 14

def on (k : K) (f : V → S → Tree) : K
  | .ok v, s => f v s
  | o, s => k o s

def orStuck {α : Type} (n : Nat) (x : Option α) (f : α → Tree) : Tree :=
  match x with
  | some a => f a
  | none => .stuck n

def consts (l : List V) : List Nat := l.filterMap fun | .k n => some n | _ => none

/-- One iteration of a loop. -/
def turn (body next : S → K → Tree) (s : S) (again : S → Tree) (k : K) : Tree :=
  let after : K := fun o s => match o with
    | .ok _ => again s
    | .brk => k (.ok .void) s
    | o => k o s
  body s fun o s => match o with
    | .ok _ | .cont => next s after
    | .brk => k (.ok .void) s
    | o => k o s

def turns (body next : S → K → Tree) : Nat → S → K → Tree
  | 0, _, _ => .stuck 0
  | n + 1, s, k => turn body next s (turns body next n · k) k

/-- The given number of iterations, then `again`. -/
def repeated (body next : S → K → Tree) (again : S → Tree) (k : K) : Nat → S → Tree
  | 0, s => again s
  | n + 1, s => turn body next s (repeated body next again k n) k

def loop (E : Env) (c : Code) (body next : S → K → Tree) (s : S) (k : K) : Tree :=
  let run (s : S) (k : K) := turn body next s (k .cont) k
  match E.hint (.loop c) s run with
  | none => turns body next E.trips (tick s 4) k
  | some e =>
    repeated body next (fun t => orStuck 27 (E.hint .again t run) fun h =>
      match cover 0 t.next .void (h.state t) .void t with
      | .leaf _ init => .loop (t.clock + 1) init
          (repeated body next (cover (t.clock + 1) t.next .void (h.state t) .void)
            (fun o u => let x := k o u; bif x.avoids (t.clock + 1) then x else .stuck 41) (h.turns + 1) (h.state t))
      | _ => .stuck 26) k e.turns (tick s 5)

abbrev Calls := String → List V → S → K → Tree

mutual
def exec (E : Env) (call : Calls) (c : Code) (s : S) (k : K) : Tree :=
    let ok (v : V) (s : S) := k (.ok v) s
    match c with
    | .unset => ok .void s
    | .num x => ok (.k x) s
    | .fn f => ok (.fn f) s
    | .glob g => orStuck 15 (E.globs.get g) fun o => ok (.ptr ⟨.glob g, 0, o.size, 0, false, none⟩) s
    | .get x => match s.vars.getD x .top with
      | .top | .void => .stuck 16
      | v => ok v s
    | .set x e => exec E call e s <| on k fun v s => orStuck 17 (setVar s x v) (ok v)
    | .bin o t a b => exec E call a s <| on k fun a s => exec E call b s <| on k fun b s => bin o t a b s ok
    | .cast f t a => exec E call a s <| on k fun a s => cast f t a s ok
    | .step z t p i => exec E call p s <| on k fun p s => exec E call i s <| on k fun i s => step E z t p i s ok
    | .narrow p m => exec E call p s <| on k fun p s => exec E call m s <| on k fun m s => match p, m with
      | .ptr p, .k m => bif p.ix.isNone && (access E s p m 1).isSome then
          ok (.ptr { p with lo := p.off, hi := p.off + m, whole := false }) s else .stuck 18
      | _, _ => .stuck 19
    | .load m p => exec E call p s <| on k fun p s => orStuck 20 (load E m p s) (ok · s)
    | .store m p v => exec E call p s <| on k fun p s => exec E call v s <| on k fun v s => orStuck 21 (store E m p v s) (ok v)
    | .copy over d f m => exec E call d s <| on k fun d s => exec E call f s <| on k fun f s => exec E call m s <| on k fun m s =>
      orStuck 22 (copy E over d f m s) (ok d)
    | .fill d v m => exec E call d s <| on k fun d s => exec E call v s <| on k fun v s => exec E call m s <| on k fun m s =>
      orStuck 23 (fill E d v m s) (ok d)
    | .apart a b c d => exec E call a s <| on k fun a s => exec E call b s <| on k fun b s => exec E call c s <| on k fun c s =>
      exec E call d s <| on k fun d s => bif separate E a b c d s then ok .void s else .stuck 43
    | .scope x m al body => exec E call m s <| on k fun m s => match m with
      | .k m => bif Nat.beq al 0 then .stuck 25 else orStuck 24 (setVar s x (.ptr ⟨.loc (s.top - E.nArg), 0, m, 0, false, none⟩)) fun s' =>
        exec E call body { s' with objs := s.objs.set s.top ⟨al, true, m, [.junk m]⟩, top := s.top + 1 } fun o t =>
          k (o.outlive E s.top) { t with vars := t.vars.map (·.outlive E s.top), top := s.top }
      | _ => .stuck 25
    | .seq a b => exec E call a s <| on k fun _ s => exec E call b s k
    | .ite c a b => exec E call c s <| on k fun c s => match c with
      | .sym _ => joined E (.branch a b) s (fun s k => truth c s (exec E call a · k) (exec E call b · k)) k
      | _ => truth c s (exec E call a · k) (exec E call b · k)
    | .loop body next => loop E body (exec E call body) (exec E call next) s k
    | .brk => k .brk s
    | .cont => k .cont s
    | .ret e => exec E call e s <| on k fun v s => k (.ret v) s
    | .call f a => exec E call f s <| on k fun f s => execs E call a s fun args s => match f with
      | .fn f => match E.pick f (consts args) with
        | some tag => bySig E tag args s ok
        | none => call f args s k
      | _ => .stuck 31
    | _ => .stuck 32

def execs (E : Env) (call : Calls) (c : Code) (s : S) (f : List V → S → Tree) : Tree :=
    match c with
    | .nil => f [] s
    | .arg a r => exec E call a s <| on (fun _ _ => .stuck 33) fun v s => match v with
      | .void | .top => .stuck 33
      | v => execs E call r s fun l s => f (v :: l) s
    | _ => .stuck 34

end

def enter (E : Env) (call : Calls) (f : String) (F : Func) (args : List V) (s : S) (k : K) : Tree :=
  bif Nat.beq args.length F.params && Nat.ble F.params F.vars then
    joined E (.call f) s (fun t k =>
      exec E call F.body { t with vars := args ++ List.replicate (F.vars - F.params) .void } fun o u => match o with
        | .ok _ => k (.ok .void) { u with vars := s.vars, top := s.top }
        | .ret v => k (.ok (v.outlive E s.top)) { u with vars := s.vars, top := s.top }
        | _ => .stuck 29) k
  else .stuck 30

/-- Each function calls only later ones. -/
def calls (E : Env) : List (String × Func) → Calls
  | [], _, _, _, _ => .stuck 28
  | (g, F) :: r, f, args, s, k => if f = g then enter E (calls E r) f F args s k else calls E r f args s k

/-! ## A whole function -/

def initPieces : List Init → Option Str
  | [] => some []
  | .val n (.int x) :: r => (initPieces r).map (cons (.const (x % 256 ^ n) n))
  | .pad n :: r => (initPieces r).map (cons (.junk n))
  | _ => none

/-- The constant data, as far as it consists of numbers. -/
def globsOf : List (Nat × List Init) → Nat → Trie Obj
  | [], _ => .nil
  | d :: r, g => match initPieces d.2 with
    | some l => bif Nat.blt 0 d.1 then (globsOf r (g + 1)).set g ⟨d.1, false, l.len, l⟩ else globsOf r (g + 1)
    | none => globsOf r (g + 1)

/-- The buffer of an argument: its inputs are the strings from number `a` on. -/
def lay (l : Str) : List Span → Nat → Str
  | [], _ => l
  | x :: r, a => lay (l.put x.1 [.seg ⟨a, 0, x.2 - x.1⟩]) r (a + 1)

def start : List Param → Nat → S → Option S
  | [], _, s => some s
  | .word _ :: r, j, s => start r (j + 1)
      { s with vars := s.vars ++ [.sym [.seg ⟨s.next, 0, 8⟩]], objs := s.objs.set j ⟨1, false, 0, []⟩, next := s.next + 1 }
  | .const v :: r, j, s => start r (j + 1) { s with vars := s.vars ++ [.k v], objs := s.objs.set j ⟨1, false, 0, []⟩ }
  | .buffer size al ins outs junk pub :: r, j, s =>
    bif isFree (.buffer size al ins outs junk pub) then start r (j + 1)
      { s with vars := s.vars ++ [.far s.next], objs := s.objs.set j ⟨1, false, 0, []⟩, next := s.next + 1 }
    else bif Nat.blt 0 size && Nat.blt 0 al && ins.all (fun x => Nat.ble x.1 x.2 && Nat.ble x.2 size) then start r (j + 1)
      { s with vars := s.vars ++ [.ptr ⟨.arg j, 0, size, 0, true, none⟩], next := s.next + ins.length,
               objs := s.objs.set j ⟨al, !(outs ++ junk).isEmpty, size, lay [.junk size] ins s.next⟩ } else none
  | _, _, _ => none

def results (s : S) : List Param → Nat → Option (List Str)
  | [], _ => some []
  | .buffer size _ _ outs _ _ :: r, j => match s.objs.get j, results s r (j + 1) with
    | some o, some t =>
      let l := outs.map fun x => o.l.mid x.1 (x.2 - x.1)
      bif l.all (·.all Piece.data) && outs.all (fun x => Nat.ble x.1 x.2 && Nat.ble x.2 size) then some (l ++ t) else none
    | _, _ => none
  | _ :: r, j => results s r (j + 1)

/-- The spans, in order, leave no gap up to `size`. -/
def covers (size : Nat) (l : List Span) : Nat → Nat → Bool
  | 0, at' => Nat.ble size at'
  | n + 1, at' => Nat.ble size at' || match l.find? fun x => Nat.ble x.1 at' && Nat.blt at' x.2 with
    | some x => covers size l n x.2
    | none => false

def filled : Param → Bool
  | .buffer size _ _ outs junk _ => (outs ++ junk).isEmpty || covers size (outs ++ junk) (outs ++ junk).length 0
  | _ => true

/-- Buffers of secret outputs are unwritten or zero. -/
def spared (s : S) : List Param → Nat → Bool
  | [], _ => true
  | .buffer size _ _ (_ :: _) [] false :: r, j =>
    (!s.dirty.elem j || match s.objs.get j with | some o => decide (o.l = [.const 0 size]) | none => false) && spared s r (j + 1)
  | _ :: r, j => spared s r (j + 1)

def finish (g : Sig) (v : V) (s : S) : Tree :=
  match results s g.params 0 with
  | some l =>
    bif g.status then orStuck 36 v.str fun x => .leaf 0 (l ++ [fit x 8]) else bif decide (v = .void) then .leaf 0 l else .stuck 37
  | none => bif decide (v = .k 0) && spared s g.params 0 then .leaf 1 [] else .stuck 35

def whole (E : Env) (fs : List (String × Func)) (g : Sig) (F : Func) : Tree :=
  orStuck 38 (start g.params 0 ⟨[], .nil, g.params.length, 0, 1, []⟩) fun s =>
    bif Nat.beq E.nArg g.params.length && Nat.beq F.params g.params.length && Nat.ble F.params F.vars && g.params.all filled then
      exec E (calls E fs) F.body { s with vars := s.vars ++ List.replicate (F.vars - F.params) .void } fun o t => match o with
        | .ok _ => finish g .void t
        | .ret v => finish g v t
        | _ => .stuck 39
    else .stuck 40

end PQ.Top
