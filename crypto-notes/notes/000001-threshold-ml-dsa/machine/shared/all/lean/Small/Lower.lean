import Small.Ir
import Processor.Tr
import Lang.Wf
import Lang.LinkDef
import Lang.PrintOnce
/-! From the language to the intermediate form. Procedures without loops and local arrays are put in line. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

/-- What the leakage of a run depends on: addresses of binary, table of callbacks, frame and arrays, the lengths of the arrays of the
entry, and the fate of commits. -/
structure Dyn where
  (base io fp : Nat)
  (ad lens : List Nat)
  durable : Nat → Bool
/-- both: an address may have an index and a displacement. tab: place of each table in the binary. gap: room for the allocator.
vec: procedures with code of their own, and its events from those of body and result. -/
structure Cfg where
  both : Bool
  tab : List (Nat × Nat)
  gap : List (Nat × Nat)
  vec : Proc → Option (Fn × (Dyn → K Unit))
/-- An array: its address is base (none: the frame pointer) + disp. -/
structure Acc where
  base : Option Nat
  disp : Nat
  len : Opd
  deriving Inhabited
/-- Variable x of the procedure h is vb + x; scr: 16 bytes of the frame for revealed scalars; frame: its size; top: in the body of an
entry. Variable 0 is io. -/
structure Ctx where
  h : Head
  vb : Nat
  arr : List Acc
  (scr frame : Nat)
  top : Bool

def sh : W → Nat | .u8 => 0 | .u16 => 1 | .u32 => 2 | .u64 => 3
def nb (w : W) : Nat := 2 ^ sh w
def mw (w : W) : Nat := if w = .u64 then 64 else 32
def fits (h : Head) (e : Expr) (w : W) : Bool := (e.width h).bits ≤ w.bits
def Ctx.acc (x : Ctx) (a : Nat) : Option Acc := x.arr[a]?

/-- An operand in a variable. -/
def inVar (o : Opd) (n : Nat) : Code × Nat × Nat :=
  match o with | .var v => (.skip, v, n) | .lit _ => (.ins (.mov n o), n, n + 1)
/-- The place of entry o + k of an array of entries of 2^s bytes at base + disp. -/
def place (both : Bool) (base : Option Nat) (disp s : Nat) (o : Opd) (k n : Nat) : Code × Ref × Nat :=
  match o with
  | .lit j => (.skip, ⟨base, none, 0, disp + (j + k) <<< s⟩, n)
  | .var v =>
    if both || (disp + k <<< s == 0 && base.isSome) then (.skip, ⟨base, some v, s, disp + k <<< s⟩, n)
    else (.ins (.lea n ⟨base, none, 0, disp + k <<< s⟩), ⟨some n, some v, s, 0⟩, n + 1)
def cmpOf : Op → Option Cond | .lt => some .lt | .le => some .le | .eq => some .eq | .ne => some .ne | _ => none
def aluOf : Op → Alu
  | .add | .wadd => .add | .sub | .wsub => .sub | .mul | .wmul => .mul | .shl | .wshl => .shl | .mulhi => .mulh
  | .and => .and | .or => .or | .xor => .xor | .shr => .shr | .rotl => .rol | _ => .div
def wraps : Op → Bool | .wadd | .wsub | .wmul | .wshl => true | _ => false
/-- The operation on operands a and b, with the result in variable n or above. -/
def binary (op : Op) (w : W) (a b : Opd) (n : Nat) : Option (Code × Opd × Nat) :=
  match cmpOf op with
  | some c => some (.ins (.set c n a b), .var n, n + 1)
  | none =>
    if op = .mod then
      some (.seq (.ins (.alu .div 64 n a b)) (.seq (.ins (.alu .mul 64 n (.var n) b)) (.ins (.alu .sub 64 n a (.var n)))), .var n, n + 1)
    else if op = .div then some (.ins (.alu .div 64 n a b), .var n, n + 1)
    else if op = .mulhi ∧ w ≠ .u64 ∨ op = .rotl ∧ w.bits < 32 then none
    else if wraps op ∧ w.bits < 32 then some (.seq (.ins (.alu (aluOf op) 32 n a b)) (.ins (.low (nb w) n n)), .var n, n + 1)
    else some (.ins (.alu (aluOf op) (mw w) n a b), .var n, n + 1)
def lit? : Expr → Option Nat | .lit k => some k | _ => none
/-- The literal term of an index. -/
def split : Expr → Nat
  | .bin op w a b => if op = .add ∧ w = .u64 then ((lit? b).or (lit? a)).getD 0 else 0
  | _ => 0

/-- The events of the code of an expression from the words that the expression shows, and the words that are left. -/
abbrev Words := Dyn → List Nat → List (List Nat) × List Nat
def Words.nil : Words := fun _ l => ([], l)
def Words.seq (a b : Words) : Words := fun d l => let r := a d l; let r' := b d r.2; (r.1 ++ r'.1, r'.2)
def Words.one (f : Dyn → Nat → List (List Nat)) : Words := fun d l => (f d (l.headD 0), l.drop 1)
def Words.op (op : Op) (w : W) : Words := fun _ l =>
  let (a, b) := (l.headD 0, l.getD 1 0)
  match op with
  | .shl | .wshl | .shr | .rotl => ([[a]], l.drop 1)
  | .div => ([[a, b]], l.drop 2)
  | .mod => ([[a, b], [a / b / 2 ^ 32, b / 2 ^ 32]], l.drop 2)
  | .mul | .wmul | .mulhi => if w = .u64 then ([[a, b]], l.drop 2) else ([], l)
  | _ => ([], l)
def Words.run (f : Words) (d : Dyn) : K Unit := do for l in (f d (← K.get)).1 do K.put l
def Words.shown (f : Words) (d : Dyn) : K Nat := do f.run d; pure ((← K.get).headD 0)

variable (C : Cfg) (x : Ctx)
/-- Code, result, the next free variable and the events; the code writes variables from n on. With ix, e is an index and a literal
term of it is left out. -/
def lowE (ix : Bool) : Expr → Nat → Option (Code × Opd × Nat × Words)
  | .lit k, n => if k < 2 ^ 64 then some (.skip, .lit k, n, .nil) else none
  | .var v, n => if v < x.h.vars.length then some (.skip, .var (x.vb + v), n, .nil) else none
  | .len a, n => (x.acc a).map fun c => (.skip, c.len, n, .nil)
  | .get a i, n => do
    let c ← x.acc a
    let (p, o, n, f) ← lowE true i n
    let s := sh (x.h.arr a).w
    let (q, r, n) := place C.both c.base c.disp s o (split i) n
    pure (.seq p (.seq q (.ins (.get (2 ^ s) n r))), .var n, n + 1, f.seq (.one fun d j => [[d.ad.getD a 0 + j <<< s]]))
  | .tab T i, n => do
    let off ← C.tab.lookup (key T.name)
    let (p, o, n, f) ← lowE true i n
    let k := if C.both then split i else 0
    let (q, r, m) := place true (some n) 0 (sh T.w) o k (n + 1)
    pure (.seq p (.seq (.ins (.tab n (off + (split i - k) <<< sh T.w))) (.seq q (.ins (.get (nb T.w) m r)))), .var m, m + 1,
      f.seq (.one fun d j => [[d.base + off + j <<< sh T.w]]))
  | .bin op w a b, n =>
    if ix ∧ op = .add ∧ w = .u64 ∧ (lit? b).isSome then lowE false a n
    else if ix ∧ op = .add ∧ w = .u64 ∧ (lit? a).isSome then lowE false b n
    else do
      guard (fits x.h a w ∧ fits x.h b (if op.isShift then .u64 else w))
      let (p, u, n, f) ← lowE false a n
      if op = .rotl ∧ lit? b = some 0 then pure (p, u, n, f.seq (.one fun _ _ => [])) else
      let (q, v, n, g) ← lowE false b n
      let (r, o, n) ← binary op w u v n
      pure (.seq p (.seq q r), o, n, f.seq (g.seq (.op op w)))
  | .sel c a b, n => do
    let (p, o, n, f) ← lowE false c n
    let (p', o, n) := inVar o n
    let (q, u, n, g) ← lowE false a n
    let (r, v, n, k) ← lowE false b n
    pure (.seq p (.seq p' (.seq q (.seq r (.ins (.sel n o u v))))), .var n, n + 1, f.seq (g.seq k))
  | .low w e, n => do
    let (p, o, n, f) ← lowE false e n
    if fits x.h e w then pure (p, o, n, f) else
    let (q, v, n) := inVar o n
    pure (.seq p (.seq q (.ins (.low (nb w) n v))), .var n, n + 1, f)
  | .fit _ e, n => lowE false e n

/-- A slice: the array that it is for a callee in line; its events, address and length. -/
def lowS (y : Slice) (n : Nat) : Option (Code × Acc × Nat × (Dyn → K (Nat × Nat))) := do
  let c ← x.acc y.a
  let (p, o, n, f) ← lowE C x true y.off n
  let (q, l, n, g) ← lowE C x false y.len n
  let s := sh (x.h.arr y.a).w
  let (r, a, n) := place C.both c.base c.disp s o (split y.off) n
  let k : Dyn → K (Nat × Nat) := fun d => do let j ← f.shown d; let m ← g.shown d; pure (d.ad.getD y.a 0 + j <<< s, m)
  if a.index.isNone then pure (.seq p (.seq q r), ⟨a.base, a.disp, l⟩, n, k)
  else pure (.seq p (.seq q (.seq r (.ins (.lea n a)))), ⟨some n, 0, l⟩, n + 1, k)
/-- The address of an array as an operand. -/
def ptr (c : Acc) (n : Nat) : Code := .ins (.lea n ⟨c.base, none, 0, c.disp⟩)
def lowArgs : List Expr → List Var → Nat → Option (Code × List Opd × Nat × (Dyn → K Unit))
  | [], _, n => some (.skip, [], n, fun _ => pure ())
  | e :: es, v :: vs, n => do
    guard (fits x.h e v.w)
    let (p, o, n, f) ← lowE C x false e n
    let (q, os, n, g) ← lowArgs es vs n
    pure (.seq p q, o :: os, n, fun d => do f.run d; g d)
  | _, _, _ => none
def lowArrs : List Slice → List Arr → Nat → Option (Code × List Acc × Nat × (Dyn → K (List (Nat × Nat))))
  | [], [], n => some (.skip, [], n, fun _ => pure [])
  | y :: ys, a :: as, n => do
    guard ((x.h.arr y.a).w = a.w ∧ (!a.out || x.h.writable y.a))
    let (p, c, n, f) ← lowS C x y n
    let (q, cs, n, g) ← lowArrs ys as n
    pure (.seq p q, c :: cs, n, fun d => do let r ← f d; let rs ← g d; pure (r :: rs))
  | _, _, _ => none
/-- Address, and length unless it is fixed, of each array. -/
def pass : List Acc → List Arr → Nat → Code × List Opd × Nat
  | c :: cs, a :: as, n =>
    let (q, os, m) := pass cs as (n + 1)
    (.seq (ptr c n) q, if a.size.isSome then .var n :: os else .var n :: c.len :: os, m)
  | _, _, n => (.skip, [], n)
def movs : Nat → List Opd → Code
  | _, [] => .skip
  | d, o :: os => .seq (.ins (.mov d o)) (movs (d + 1) os)
def loops : Stmt → Bool
  | .seq a b | .ite _ a b => loops a || loops b
  | .set .. | .put .. | .skip => false
  | .call g b .. => !g.locals.isEmpty || loops b
  | _ => true
def inline (g : Head) (body : Stmt) : Bool := g.locals.isEmpty && !loops body
/-- for i in lo..hi, with i in variable i and the bound in variable n; the events before the rounds, from the values of lo and hi -/
def counted (i : Nat) (lo hi : Opd) (n : Nat) (body : Code) : Code × (Nat → Nat → K Unit) :=
  let go := Code.loop i (match hi with | .lit _ => hi | _ => .var n) 1 (.seq body (.ins (.alu .add 64 i (.var i) (.lit 1))))
  match lo, hi with
  | .lit l, .lit h => if l < h then (.seq (.ins (.mov i lo)) go, fun l h => K.put [h - l]) else (.skip, fun _ _ => pure ())
  | _, _ => (.seq (.ins (.mov n hi)) (.seq (.ins (.mov i lo)) (.ite .lt (.var i) (.var n) go .skip)),
    fun l h => if l < h then do K.put [1]; K.put [h - l] else K.put [0])
/-- Copies the entries of 2^s bytes of b to a; variables from n on; the events from both addresses and the length. -/
def copied (s : Nat) (a b : Acc) (n : Nat) : Code × (Nat → Nat → Nat → K Unit) :=
  let c := counted (n + 2) (.lit 0) a.len (n + 3)
    (.seq (.ins (.get (2 ^ s) (n + 4) ⟨some (n + 1), some (n + 2), s, 0⟩)) (.ins (.put (2 ^ s) ⟨some n, some (n + 2), s, 0⟩ (.var (n + 4)))))
  (.seq (ptr a n) (.seq (ptr b (n + 1)) c.1), fun u v k => do
    c.2 0 k; K.rep (fun j => do K.put [v + j <<< s]; K.put [u + j <<< s]) k 0)
def assign (v : Nat) (w : W) (o : Opd) : Option Code :=
  if v < x.h.vars.length ∧ w.bits ≤ (x.h.var v).w.bits then some (.ins (.mov (x.vb + v) o)) else none
def bytesArr (y : Slice) (written : Bool) : Bool := (x.h.arr y.a).w = .u8 && (!written || x.h.writable y.a)

end Small
