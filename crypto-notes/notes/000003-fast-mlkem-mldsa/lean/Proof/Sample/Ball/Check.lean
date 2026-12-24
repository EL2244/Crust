import Proof.Sample.Check
import Proof.Sample.Ball.Spec
/-!
# The check of the routine for the challenge

Byte n of eight words is the position of term n.  The code is cut at the call, at the head of the loop and after it.
An iteration is checked for each step i, each ordering of i and the byte that is drawn, and each term, at that position or not.
A way is a path through the code from one cut to the next.
-/
namespace PQ.Sample.Ball
open Isa Isa.Core X86 Sym

/-- The registers: inputs 0 to 4, the positions 5 to 12, 13 the first eight bytes or the pointer to them, and on AArch64 14 the return address. -/
structure Regs where
  out : Loc
  sp : Loc
  ptr : Loc
  stop : Loc
  step : Loc
  places : List Loc
  signs : Loc
  pointer : Bool
  deriving Repr, Inhabited

def link (a64 : Bool) : List Loc := if a64 then [A64.link] else []
def Regs.all (r : Regs) (a64 : Bool) : List Loc := [r.out, r.sp, r.ptr, r.stop, r.step] ++ r.places ++ r.signs :: link a64

structure Cut where
  pc : Nat
  fixed : List (Loc × Val)
  deriving Repr, Inhabited

def Cut.run (c : Cut) (ins : List Loc) : Run := ⟨inputs 0 (ins.map (·, [])) (fixedRegs c.fixed), .code c.pc, [], [], [], []⟩

/-! ### Facts on words -/

structure Fact where
  x : List Slice
  y : List Slice
  eq : Bool       -- x = y, or x < y
  holds : Bool

def nf (l : List Slice) (w : Nat) : List Slice :=
  match const? (norm (fit l w)) with
  | some v => whole (.c v)
  | none => norm (fit l w)

def findFact (eq : Bool) (x y : List Slice) : List Fact → Option Bool
  | [] => none
  | f :: r => bif f.eq == eq && sameSlices f.x x && sameSlices f.y y then some f.holds else findFact eq x y r

def findEq (fs : List Fact) (x y : List Slice) : Option Bool := (findFact true x y fs).or (findFact true y x fs)

def byFact (x : Text) (fs : List Fact) (v : Vals) : Stmt → Option Bool
  | .op .ltu a b _ => findFact false (nf (look v a) 64) (nf (look v b) 64) fs
  | .op (.borrow w) a b (.c z) => bif Nat.beq z.toNat 0 && Nat.ble w 64 then findFact false (nf (look v a) w) (nf (look v b) w) fs else none
  | .op .eqz (.n k) _ _ =>
    match x.defs.get k with
    | some (.op .xor a b _) | some (.op .sub a b _) => findEq fs (nf (look v a) 64) (nf (look v b) 64)
    | _ => none
  | _ => none

def evalF (x : Text) (fs : List Fact) : List Nat → Vals → Vals
  | [], v => v
  | i :: r, v =>
    match (x.defs.get i).bind (byFact x fs v) with
    | some b => evalF x fs r (v.set i (whole (.c (W.ofBool b))))
    | none => evalF x fs r (evalNode x v i)

/-- Node `i` with the byte from bit `lo` given. -/
def around (i lo : Nat) (l : List Slice) : List Slice := norm (⟨.n i, 0, lo⟩ :: (fit l 8 ++ [⟨.n i, lo + 8, 56 - lo⟩]))

def evalByte (x : Text) (lo : Nat) (v : Vals) (i : Nat) : Vals :=
  let part (a : Atom) := skip (fit (look v a) 64) lo
  match x.defs.get i with
  | some (.op o a b c) =>
    match bitwise o with
    | some imm => v.set i (around i lo (ternOwn imm i 9 lo (part a) (part b) (part c)))
    | none => v
  | some (.cat l) => v.set i (around i lo (through v (fit (skip l lo) 8)))
  | _ => v

/-- Odd numbers `2 i + 1` ask for one byte of node `i` only. -/
def evalLane (x : Text) (fs : List Fact) (lo : Nat) : List Nat → Vals → Vals
  | [], v => v
  | k :: r, v => evalLane x fs lo r (bif Nat.beq (k % 2) 0 then evalF x fs [k / 2] v else evalByte x lo v (k / 2))

/-! ### Addresses: a node plus a constant -/

def basedAtom (T : Trie (Nat × W)) (i : Nat) : Nat × W := (T.get i).getD (i, 0)

def based (x : Text) : List Nat → Trie (Nat × W) → Trie (Nat × W)
  | [], T => T
  | i :: r, T =>
    match x.defs.get i with
    | some (.op .add (.n a) (.c w) _) => based x r (T.set i ((basedAtom T a).1, (basedAtom T a).2 + w))
    | some (.op .sub (.n a) (.c w) _) => based x r (T.set i ((basedAtom T a).1, (basedAtom T a).2 - w))
    | _ => based x r T

structure At where
  a64 : Bool
  x : Text
  T : Trie (Nat × W)
  R : Run

def At.atom (w : At) (a : Atom) (i o : Nat) : Bool :=
  match a with
  | .n k => basedAtom w.T k == (i, BitVec.ofNat 64 o)
  | _ => false

def At.sv (w : At) (v : SV) (i o : Nat) : Bool :=
  match v with
  | .n k => w.atom (.n k) i o
  | _ => false

def At.reg (w : At) (l : Loc) (i o : Nat) : Bool := (w.R.regs.get l).any (w.sv · i o)

def svSlices : SV → Option (List Slice)
  | .c v => some (whole (.c v))
  | .n i => some (whole (.n i))
  | .cat l => some l
  | _ => none

/-- Bits of a register. -/
def At.bits (w : At) (v : Vals) (l : Loc) (lo len : Nat) : Option (List Slice) :=
  ((w.R.regs.get l).bind svSlices).map fun s => nf (through v (skip (fit s 64) lo)) len

def At.regIs (w : At) (v : Vals) (l : Loc) (n : Nat) : Bool := (w.bits v l 0 64).any (constIs · n)

def At.load (w : At) (l : Load) : Bool :=
  l.tab.isNone && Nat.blt l.size 256 && (w.x.defs.get l.first).any (·.same (.app l.size [l.addr] ((l.size + 7) / 8)))

def At.kept (w : At) : Bool :=
  let g : Sig := { a64 := w.a64, params := [] }
  (g.saved ++ g.fixed).all fun l => (w.R.regs.get l).isNone

/-- The load of the return address; input `sp` is the stack pointer. -/
def At.isBack (w : At) (sp : Nat) (l : Load) : Bool := !w.a64 && w.load l && Nat.beq l.size 8 && w.atom l.addr sp 0

/-- The way returns the value `n`; `lk` is the input with the return address on AArch64. -/
def At.returns (w : At) (v : Vals) (sp lk n : Nat) : Bool :=
  let g : Sig := { a64 := w.a64, params := [] }
  w.kept && w.regIs v g.value n && w.reg g.sp sp (if w.a64 then 0 else 8) &&
  (if w.a64 then w.sv w.R.rip lk 0 else
    w.R.regs.get Loc.mxcsr == some (.c 0x1fbf) && w.R.loads.any fun l => w.isBack sp l && w.R.rip == .n l.first)

def At.goes (w : At) (c : Cut) : Bool :=
  w.kept && w.R.stores.isEmpty && w.R.rip == .code c.pc && c.fixed.all fun e => w.R.regs.get e.1 == some (valSV e.2)

def At.refuted (w : At) (v : Vals) : Bool := w.R.asm.any (refutes v)

def zipAll {α : Type} (f : α → Nat → Bool) : List α → Nat → Bool
  | [], _ => true
  | a :: r, i => f a i && zipAll f r (i + 1)

/-! ### The call: inputs 0 the output, 1 the stack pointer, 2 the bytes, 3 the return address -/

def callCut (g : Call) (entry : Nat) : Cut :=
  ⟨entry, (if g.a64 then [] else [(Loc.mxcsr, .c 0x1fbf)]) ++
    [(g.sig.arg 2, .c (BitVec.ofNat 64 g.len)), (g.sig.arg 3, .c (BitVec.ofNat 64 g.tau))]⟩

def callIns (g : Call) : List Loc := [g.sig.arg 0, g.sig.sp, g.sig.arg 1] ++ link g.a64

def firstEight (w : At) (l : Load) : Bool := w.load l && Nat.beq l.size 8 && w.atom l.addr 2 0

def callOk (g : Call) (r : Regs) (loop : Cut) (w : At) : Bool :=
  Nat.beq r.places.length 8 && w.goes loop && w.reg r.out 0 0 && w.reg r.sp 1 0 && w.reg r.ptr 2 8 && w.reg r.stop 2 g.len && w.regIs .nil r.step (256 - g.tau) &&
  r.places.all (w.regIs .nil · (2 ^ 64 - 1)) && (!g.a64 || w.reg A64.link 3 0) && w.R.loads.all (firstEight w) &&
  (if r.pointer then w.reg r.signs 2 0 else w.R.loads.any fun l => firstEight w l && w.reg r.signs l.first 0)

/-! ### One iteration -/

def carried (r : Regs) (w : At) : Bool :=
  w.reg r.out 0 0 && w.reg r.sp 1 0 && w.reg r.signs 13 0 && (!w.a64 || w.reg A64.link 14 0)

def isByte (w : At) (l : Load) : Bool := w.load l && Nat.beq l.size 1 && w.atom l.addr 2 0

def setAll (l : List Slice) : List Load → Vals → Vals
  | [], v => v
  | x :: r, v => (setAll l r v).set x.first l

def place (n : Nat) : List Slice := [⟨.n (5 + n / 8), 8 * (n % 8), 8⟩]
def num (n : Nat) : List Slice := whole (.c (BitVec.ofNat 64 n))

def pointers (lt : Bool) : List Fact := [⟨whole (.n 2), whole (.n 3), false, lt⟩, ⟨whole (.n 2), whole (.n 3), true, !lt⟩]

/-- No byte is left: the way is not taken, or returns 0. -/
def endOk (ids : List Nat) (w : At) : Bool :=
  let v := evalF w.x (pointers false) ids .nil
  w.refuted v || (w.R.stores.isEmpty && w.R.loads.all (w.isBack 1) && w.returns v 1 14 0)

def laneOk (tau : Nat) (r : Regs) (w : At) (fs : List Fact) (v : Vals) (i : Nat) (j : List Slice) (cone : List Nat) (n : Nat) (e : Bool) : Bool :=
  (w.bits (evalLane w.x (⟨nf (place n) 64, nf j 64, true, e⟩ :: fs) (8 * (n % 8)) cone v) (r.places.getD (n / 8) 0) (8 * (n % 8)) 8).any
    (sameSlices · (nf (bif e then num i else bif Nat.beq (256 - tau + n) i then j else place n) 8))

/-- Step `i`; the byte is below i (0), equal (1) or above (2). -/
def turnOk (tau : Nat) (r : Regs) (loop last : Cut) (conds shared : List Nat) (cones : List (List Nat)) (i c : Nat) (w : At) : Bool :=
  let bytes := w.R.loads.filter (isByte w)
  let b : List Slice := bif Nat.beq c 1 then num i else [⟨.n (bytes.headD default).first, 0, 8⟩]
  let fs := pointers true ++ bif bytes.isEmpty then [] else [⟨nf b 64, nf (num i) 64, false, Nat.beq c 0⟩, ⟨nf (num i) 64, nf b 64, false, Nat.beq c 2⟩,
    ⟨nf b 64, nf (num i) 64, true, Nat.beq c 1⟩]
  let v0 := evalF w.x fs conds (setAll b bytes (Trie.nil.set 4 (num i)))
  let v := evalF w.x fs shared v0
  let next := bif Nat.beq c 2 then i else i + 1
  w.refuted v0 ||
    (!bytes.isEmpty && w.R.loads.all (isByte w) && carried r w && w.regIs v r.step next && w.reg r.ptr 2 1 && w.reg r.stop 3 0 &&
      w.goes (bif Nat.beq next 256 then last else loop) && Nat.beq cones.length tau &&
      zipAll (fun cone n => let j := bif Nat.beq c 0 then b else num i
        laneOk tau r w fs v i j cone n true && laneOk tau r w fs v i j cone n false) cones 0)

/-! ### The offsets -/

/-- Bit `n` of the first eight bytes is `s`, in all loads that have it. -/
def fixSign (w : At) (n s : Nat) : List Load → Vals → Vals
  | [], v => v
  | l :: r, v =>
    let o := 8 * (basedAtom w.T (match l.addr with | .n k => k | _ => 0)).2.toNat
    bif w.isBack 1 l || !(Nat.ble o n && Nat.blt n (o + 8 * l.size)) then fixSign w n s r v else fix (fixSign w n s r v) l.first (n - o) 1 s

def isSigns (w : At) (l : Load) : Bool :=
  match l.addr with
  | .n k => w.load l && Nat.beq (basedAtom w.T k).1 13 && Nat.ble ((basedAtom w.T k).2.toNat + l.size) 8
  | _ => false

/-- The stores, newest first, at their offsets in the output; none overlaps an older one. -/
def tiles (w : At) : List Store → List Nat → Bool
  | [], [] => true
  | s :: r, o :: os => w.atom s.addr 0 o && Nat.ble (o + s.size) 128 &&
      (r.zip os).all (fun e => Nat.ble (o + s.size) e.2 || Nat.ble (e.2 + e.1.size) o) && tiles w r os
  | _, _ => false

def entryOk (r : Regs) (w : At) (offs : List Nat) (base : Vals) (cone : List Nat) (n : Nat) : Bool :=
  match (w.R.stores.zip offs).find? fun e => Nat.ble e.2 (2 * n) && Nat.ble (2 * n + 2) (e.2 + e.1.size) && Nat.beq (e.2 % 2) 0 with
  | none => false
  | some (st, o) =>
    allBelow (fun s =>
      let v := bif r.pointer then fixSign w n s w.R.loads base else fix base 13 n 1 s
      allBelow (fun p =>
        constIs (lane 2 (evalAll w.x cone (fix v (5 + n / 8) (8 * (n % 8)) 8 p)) st (n - o / 2)) (256 + 256 * s - p)) 256) 2

def lastOk (r : Regs) (offs shared : List Nat) (w : At) : Bool :=
  w.R.loads.all (fun l => w.isBack 1 l || (r.pointer && isSigns w l)) && tiles w w.R.stores offs &&
    w.returns (evalAll w.x shared .nil) 1 14 1

def entriesOk (r : Regs) (offs shared : List Nat) (cones : List (List Nat)) (from_ : Nat) (w : At) : Bool :=
  zipAll (entryOk r w offs (evalAll w.x shared .nil)) cones from_

/-! ### What is observed depends on the inputs and on what is loaded -/

def isCode : SV → Bool
  | .code _ => true
  | _ => false

def svPub (t : Trie Unit) : SV → Bool
  | .c _ => true
  | .n i => (t.get i).isSome
  | .cat l => l.all (·.src.isPub t)
  | _ => false

def plainLoad (w : At) (nIn : Nat) (l : Load) : Bool :=
  match l.addr with
  | .n k => w.load l && Nat.blt 0 l.size && Nat.blt (basedAtom w.T k).1 nIn
  | _ => false

def opens (nIn : Nat) (ids outs : List Nat) (w : At) : Bool :=
  let t := taint w.x ids (marks (List.range nIn ++ w.R.loads.map (·.first)))
  w.R.loads.all (plainLoad w nIn) && w.R.leaks.all (·.isPub t) && (!isCode w.R.rip || outs.all fun l => (w.R.regs.get l).any (svPub t))

/-! ### All ways from a cut -/

def ways (a64 : Bool) (c : Cfg) (m : SMem) (cut : Cut) (ins : List Loc) (pl : Plan) (f : At → Bool) : Bool :=
  match explore c m pl (cut.run ins) (Bld.init ins.length) with
  | some (Rs, B) =>
    let x : Text := ⟨c, m, defsOf B.rev⟩
    let T := based x (B.rev.reverse.map (·.1)) .nil
    plainBody B.rev && wfBody ins.length B.body && ins.all (Nat.blt · Loc.count) && cut.fixed.all (Nat.blt ·.1 Loc.count) &&
      Rs.all fun R => f ⟨a64, x, T, R⟩
  | none => false

def turns (tau : Nat) (r : Regs) (loop last : Cut) (conds shared : List Nat) (cones : List (List Nat)) (from_ n : Nat) (w : At) : Bool :=
  allBelow (fun k => allBelow (fun c => turnOk tau r loop last conds shared cones (from_ + k) c w) 3) n

end PQ.Sample.Ball
