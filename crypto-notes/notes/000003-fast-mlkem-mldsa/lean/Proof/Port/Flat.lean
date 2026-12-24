import Proof.Port.Tight
import Isa.IR
/-! # A branch-free execution as a function on words (soundness in `FlatSound`) -/
namespace PQ.Port
open Isa Isa.Sym PQ.Top
open NistP.Edge (Ty)

/-- A number, as slices of words from bit 0 on. -/
abbrev Bits := List Slice

def width : Bits → Nat
  | [] => 0
  | s :: r => s.len + width r

def zero (n : Nat) : Slice := ⟨.c 0, 0, n⟩
def Slice.isZero (s : Slice) : Bool := match s.src with
  | .c v => Nat.beq ((v.toNat >>> s.lo) % 2 ^ s.len) 0
  | .n _ => Nat.beq s.len 0

/-- Adjacent slices are joined, and zeros at the top are left out. -/
def push (s : Slice) : Bits → Bits
  | [] => bif Slice.isZero s then [] else [s]
  | t :: r => bif Slice.isZero s then (bif Slice.isZero t then zero (s.len + t.len) :: r else bif Nat.beq s.len 0 then t :: r else zero s.len :: t :: r)
    else bif decide (s.src = t.src) && Nat.beq (s.lo + s.len) t.lo then ⟨s.src, s.lo, s.len + t.len⟩ :: r else s :: t :: r

def low : Bits → Nat → Bits
  | [], _ => []
  | s :: r, n => bif Nat.ble n s.len then push ⟨s.src, s.lo, n⟩ [] else push s (low r (n - s.len))

def high : Bits → Nat → Bits
  | [], _ => []
  | s :: r, n => bif Nat.ble n s.len then push ⟨s.src, s.lo + n, s.len - n⟩ r else high r (n - s.len)

/-- `a` in the first `n` bits, which it does not exceed, then `b`. -/
def beside : Bits → Nat → Bits → Bits
  | [], n, b => push (zero n) b
  | s :: r, n, b => push s (beside r (n - s.len) b)

structure St where
  strs : Trie (Nat × Nat)     -- the first word and the size of an input
  vals : Trie Bits
  atoms : Nat
  next : Nat
  first : Nat := 0            -- nodes before this one are inputs

abbrev Out := Option (List Stmt × List Atom)

/-- What takes the statements. `Out` collects them; `Parts` has a second instance, which compares them with a given list. -/
class Sink (α : Type) where
  put : Stmt → α → α
  fail : α

instance : Sink Out := ⟨fun s => Option.map fun x => (s :: x.1, x.2), none⟩

variable {α : Type} [Sink α]
open Sink (fail)

def emit (s : Stmt) (S : St) (k : Atom → St → α) : α := Sink.put s (k (.n S.next) { S with next := S.next + 1 })

def pieceBits (S : St) : Piece → Option Bits
  | .const v n => bif Nat.ble n 8 then some (push ⟨.c (BitVec.ofNat 64 v), 0, 8 * n⟩ []) else none
  | .seg s => match S.vals.get s.a, S.strs.get s.a with
    | some l, _ => bif Nat.ble (s.lo + s.n) 8 then some (low (high l (8 * s.lo)) (8 * s.n)) else none
    | none, some x => bif Nat.ble (s.lo + s.n) x.2 && Nat.ble s.n 8 then
        some (low (high [⟨.n (x.1 + s.lo / 8), 0, 64⟩, ⟨.n (x.1 + s.lo / 8 + 1), 0, 64⟩] (8 * (s.lo % 8))) (8 * s.n)) else none
    | none, none => none
  | _ => none

def strBits (S : St) : Str → Option Bits
  | [] => some []
  | p :: r => match pieceBits S p, strBits S r with
    | some a, some b => some (beside a (8 * p.len) b)
    | _, _ => none

def number (S : St) (l : Str) : Option Bits := bif Nat.ble l.len 8 then strBits S l else none

/-- A word whose first `w` bits are those of the number; a constant is extended by its sign if `signed`. -/
def atom (l : Bits) (w : Nat) (signed : Bool) (S : St) (k : Atom → St → α) : α :=
  match l with
  | [] => k (.c 0) S
  | ⟨.n i, 0, n⟩ :: r => bif Nat.ble w n && (Nat.beq n 64 || Nat.ble S.first i) then k (.n i) S else emit (.cat (⟨.n i, 0, n⟩ :: r)) S k
  | [⟨.c v, 0, n⟩] => let x := BitVec.ofNat 64 (v.toNat % 2 ^ n)
    k (.c (bif signed then Op.eval (.sext w) x 0 0 else x)) S
  | l => emit (.cat l) S k

def result (a : Atom) (w : Nat) : Bits := push ⟨a, 0, w⟩ []

def arith (o : Op) (w : Nat) (signed : Bool) (a b : Bits) (S : St) (k : Bits → St → α) : α :=
  bif Nat.ble w 64 then atom a w signed S fun x S => atom b w signed S fun y S => emit (.op o x y (.c 0)) S fun r S => k (result r w) S
  else fail

/-- The number, read in `w` bits with its sign, as a word. -/
def extend (a : Bits) (w : Nat) (S : St) (k : Atom → St → α) : α :=
  atom a w false S fun x S => bif Nat.beq w 64 then k x S else emit (.op (.sext w) x (.c 0) (.c 0)) S k

def constant : Bits → Option Nat
  | [] => some 0
  | [⟨.c v, 0, n⟩] => some (v.toNat % 2 ^ n)
  | _ => none

def lead : Bits → Nat
  | s :: _ => bif Slice.isZero s then s.len else 0
  | [] => 64

def mask (b : Bits) : Option Nat := (constant b).bind fun m => bif Nat.beq (2 ^ (m + 1).log2) (m + 1) then some (m + 1).log2 else none

def binary (o : NistP.Edge.Op) (t : Ty) (a b : Bits) (S : St) (k : Bits → St → α) : α :=
  let w := t.bits
  let both := max (width a) (width b)
  bif Nat.ble w 64 && Nat.blt 0 w && t.wraps then
    match o with
    | .add => arith .add w t.signed a b S k
    | .sub => arith .sub w t.signed a b S k
    | .mul => arith .mul w t.signed a b S k
    | .xor => arith .xor both false a b S k
    | .and => match mask b with
      | some n => bif Nat.ble n 64 then atom (low a n) n false S fun x S => k (result x n) S else fail
      | none => arith .and both false a b S k
    | .or => bif Nat.ble (width a) (lead b) then k (beside a (width a) (high b (width a))) S
      else bif Nat.ble (width b) (lead a) then k (beside b (width b) (high a (width b))) S
      else bif decide (a = b) then k a S else arith .or both false a b S k
    | .shl => match constant b with
      | some n => bif Nat.blt n w then (bif t.signed then arith .mul w true a (result (.c (BitVec.ofNat 64 (2 ^ n))) 64) S k
          else k (low (push (zero n) a) w) S) else fail
      | none => fail
    | .shr => match constant b with
      | some n => bif Nat.blt n w && Nat.ble (width a) w then
          bif !t.signed || Nat.blt (width a) w then k (high a n) S
          else extend a w S fun x S => emit (.op .sar x (.c (BitVec.ofNat 64 n)) (.c 0)) S fun r S => k (result r w) S
        else fail
      | none => fail
    | _ => fail
  else fail

def convert (s t : Ty) (a : Bits) (S : St) (k : Bits → St → α) : α :=
  bif Nat.ble s.bits 64 && Nat.ble (width a) s.bits && Nat.ble t.bits 64 then
    bif !s.signed || Nat.ble t.bits s.bits || Nat.blt (width a) s.bits then k (low a t.bits) S
    else extend a s.bits S fun x S => k (result x t.bits) S
  else fail

def St.name (S : St) (l : Bits) : St := { S with vals := S.vals.set S.atoms l, atoms := S.atoms + 1 }

/-- The given number of words from the start of a string. -/
def words (l : Str) : Nat → St → (List Atom → St → α) → α
  | 0, S, k => k [] S
  | n + 1, S, k => match number S (l.front 8) with
    | some b => atom b 64 false S fun x S => words (l.back 8) n S fun r S => k (x :: r) S
    | none => fail

def results : List Str → St → Out
  | [], _ => some ([], [])
  | l :: r, S => words l ((l.len + 7) / 8) S fun x S => (results r S).map fun y => (y.1, x ++ y.2)

def onBin (o : NistP.Edge.Op) (t : Ty) (a b : Str) (rest : St → α) (S : St) : α :=
  match number S a, number S b with
  | some a, some b => binary o t a b S fun r S => rest (S.name r)
  | _, _ => fail

def onCast (s t : Ty) (a : Str) (rest : St → α) (S : St) : α :=
  match number S a with
  | some a => convert s t a S fun r S => rest (S.name r)
  | none => fail

def onCall (ins : List In) (rest : St → α) (S : St) : α :=
  match ins with
  | [.part l none 200] => bif Nat.beq l.len 200 && l.all Piece.data then words l 25 S fun x S =>
      Sink.put (.app 0 x 25) (rest { S with strs := S.strs.set S.atoms (S.next, 200), atoms := S.atoms + 1, next := S.next + 25 })
    else fail
  | _ => fail

/-- Translates a tree as far as it goes on in one line, and leaves the rest to `stop`. -/
def follow (stop : Tree → St → α) : Tree → St → α
  | .bin o t a b rest => onBin o t a b (follow stop rest)
  | .cast s t a rest => onCast s t a (follow stop rest)
  | .call _ ins rest => onCall ins (follow stop rest)
  | T => stop T

def close (sizes : List Nat) : Tree → St → Out
  | .leaf 0 vals, S => bif decide (vals.map (·.len) = sizes) then results vals S else none
  | _, _ => none

def flat (sizes : List Nat) : Tree → St → Out := follow (close sizes)

/-- The first word and the size of each input that is not dropped. -/
def kept : List (Option Nat) → List Nat → Nat → Nat → Trie (Nat × Nat)
  | none :: d, n :: r, j, w => (kept d r (j + 1) (w + (n + 7) / 8)).set j (w, n)
  | some _ :: d, n :: r, j, w => kept d r (j + 1) (w + (n + 7) / 8)
  | _, _, _, _ => .nil

def stateSig : Sig := { a64 := true, params := [.buffer 200 8 [(0, 200)] [(0, 200)] [] false] }

/-- Calls of `callee`, which works on 25 words in place, are not followed. -/
def plainEnv (globs : Trie Obj) (g : Sig) (callee : Option String := none) : Top.Env :=
  { globs, nArg := g.params.length, pick := fun f _ => bif decide (callee = some f) then some [] else none, sig := fun _ => stateSig,
    strict := fun _ => true, most := 512, trips := 2000, hint := fun _ _ _ => none }

def runTight (callee : Option String) (globs : Trie Obj) (g : Sig) (fs : List (String × NistP.Edge.Func)) (F : NistP.Edge.Func) : Out :=
  flat g.outSizes (whole (plainEnv globs g.tight callee) fs g.tight F) ⟨kept g.dropped g.inSizes 0 0, .nil, g.inSizes.length, g.size, g.size⟩

abbrev runFlat := runTight none

def sized (g : Sig) (nIn : Nat) : Bool :=
  Nat.beq nIn g.size && Nat.beq (g.inSizes.map fun n => (n + 7) / 8).sum nIn && g.tight.params.all (!isFree ·) && g.sane

end PQ.Port
