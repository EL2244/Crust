import NistP.Small.Check.Taint
import Isa.Sym.Trie
/-!
# Runs in small steps, on values that are known, the same in two runs, or secret (not trusted: Small/Step)

One machine serves two kinds of statements.  If strict, it makes all tests of the language and shows that a call ends.  If not, it follows both ways of
tests of public values and shows that two calls look alike.  Memory is kept in words, and equal words in a row are kept once.
-/
namespace NistP.Small.Step
open NistP.Edge NistP.Small.Taint Isa.Sym

/-- Makes the kernel compute n before it goes on. -/
def force {α : Type} (n : Nat) (k : Nat → α) : α := match n with | 0 => k 0 | m + 1 => k (Nat.succ m)

/-- A value for each number: those below p are in l. -/
inductive Seg (α : Type) where
  | leaf (a : α) | split (p : Nat) (l r : Seg α)
  deriving Inhabited

namespace Seg
variable {α : Type}
def get : Seg α → Nat → α
  | leaf a, _ => a
  | split p l r, k => bif Nat.ble p k then r.get k else l.get k
/-- For the numbers from lo up to hi: s from a up to b, t elsewhere.  The interval is halved at most d times. -/
def carve (t : Seg α) (a b : Nat) (s : Nat → Nat → Seg α) : Nat → Nat → Nat → Seg α
  | 0, lo, hi => split a t (split b (s (max lo a) (min hi b)) t)
  | d + 1, lo, hi => bif Nat.ble a lo && Nat.ble hi b then s lo hi else bif Nat.ble b lo || Nat.ble hi a then t else
      split (Nat.shiftRight (Nat.add lo hi) 1) (carve t a b s d lo (Nat.shiftRight (Nat.add lo hi) 1)) (carve t a b s d (Nat.shiftRight (Nat.add lo hi) 1) hi)
def paste (a b : Nat) (s : Nat → Nat → Seg α) : Seg α → Nat → Nat → Seg α
  | leaf x, lo, hi => carve (leaf x) a b s (Nat.add (Nat.log2 (Nat.sub hi lo)) 2) lo hi
  | split p l r, lo, hi => bif Nat.ble a lo && Nat.ble hi b then s lo hi else bif Nat.ble b lo || Nat.ble hi a then split p l r else
      split p (paste a b s l lo p) (paste a b s r p hi)
def path (t : Seg α) (k : Nat) (x : α) : Nat → Nat → Nat → Seg α
  | 0, _, _ => split k t (split (Nat.succ k) (leaf x) t)
  | d + 1, lo, hi => bif Nat.beq (Nat.succ lo) hi then leaf x else
      bif Nat.ble (Nat.shiftRight (Nat.add lo hi) 1) k then split (Nat.shiftRight (Nat.add lo hi) 1) t (path t k x d (Nat.shiftRight (Nat.add lo hi) 1) hi)
      else split (Nat.shiftRight (Nat.add lo hi) 1) (path t k x d lo (Nat.shiftRight (Nat.add lo hi) 1)) t
def set (k : Nat) (x : α) : Seg α → Nat → Nat → Seg α
  | leaf y, lo, hi => bif Nat.beq (Nat.succ lo) hi then leaf x else path (leaf y) k x (Nat.add (Nat.log2 (Nat.sub hi lo)) 2) lo hi
  | split p l r, lo, hi => bif Nat.ble p k then split p l (set k x r p hi) else split p (set k x l lo p) r
/-- The values from a up to b, moved from s to d. -/
def move (s d a b : Nat) : Seg α → Seg α
  | leaf x => leaf x
  | split p l r => bif Nat.ble b p then move s d a b l else bif Nat.ble p a then move s d a b r else split (Nat.sub (Nat.add p d) s) (move s d a b l) (move s d a b r)
def all (q : α → Bool) (a b : Nat) : Seg α → Bool
  | leaf x => q x
  | split p l r => bif Nat.ble b p then all q a b l else bif Nat.ble p a then all q a b r else all q a b l && all q a b r
/-- The values at i and behind it. -/
def pair {β : Type} : Seg α → Nat → (α → α → β) → β
  | leaf x, _, k => k x x
  | split p l r, i, k => bif Nat.ble p i then pair r i k else bif Nat.beq p (Nat.succ i) then k (get l i) (get r p) else pair l i k
/-- Where the values from a up to b without q end (a search). -/
def busy (q : α → Bool) (a b : Nat) : Seg α → Nat
  | leaf x => bif q x then a else b
  | split p l r => bif Nat.ble b p then busy q a b l else bif Nat.ble p a then busy q a b r else force (busy q p b r) fun e => bif Nat.beq e p then busy q a p l else e
def map (f : α → α) : Seg α → Seg α
  | leaf x => leaf (f x)
  | split p l r => split p (map f l) (map f r)
end Seg

/-- Eight cells; of few, those that the bits of mask name hold bytes. -/
inductive Word where
  | num (n : Nat) | val (v : Val) | pub | sec | unset | mix (l : List (A Cell)) | few (n mask : Nat)
  deriving Inhabited

def Word.cell : Word → Nat → A Cell
  | .num n, i => .known (.byte (UInt8.ofNat (n >>> (8 * i))))
  | .val v, i => .known (.part v i)
  | .pub, _ => .pub | .sec, _ => .sec | .unset, _ => .known .unset
  | .mix l, i => l.getD i .sec
  | .few n mask, i => .known (bif mask.testBit i then .byte (UInt8.ofNat (n >>> (8 * i))) else .unset)
def Word.cells (w : Word) : List (A Cell) := match w with
  | .mix [a, b, c, d, e, f, g, h] => [a, b, c, d, e, f, g, h]
  | w => [w.cell 0, w.cell 1, w.cell 2, w.cell 3, w.cell 4, w.cell 5, w.cell 6, w.cell 7]
def bytesOf : List (A Cell) → Option Nat
  | [] => some 0
  | .known (.byte b) :: r => (bytesOf r).map fun n => Nat.add b.toNat (Nat.mul 256 n)
  | _ => none
def isSec : A Cell → Bool | .sec => true | _ => false
def isPub : A Cell → Bool | .pub => true | _ => false
def pack (l : List (A Cell)) : Word :=
  bif Nat.beq l.length 8 then bif l.all isSec then .sec else bif l.all isPub then .pub else match bytesOf l with | some n => .num n | none => .mix l else .mix l
def Word.open : Word → Bool | .sec => false | .mix l => Nat.beq l.length 8 && l.all A.open | _ => true
def older (b : Nat) : A Cell → Bool | .known c => c.before b | _ => false
def Word.older (b : Nat) : Word → Bool | .num _ | .unset | .few .. => true | .val v => v.before b | .mix l => Nat.beq l.length 8 && l.all (Step.older b) | _ => false
def Word.number : Word → Bool | .num _ => true | _ => false
def isZero : A Cell → Bool | .known (.byte b) => Nat.beq b.toNat 0 | _ => false
def Word.zero : Word → Bool | .num n => Nat.beq n 0 | _ => false
def Word.even : Word → Bool | .mix _ => false | _ => true

inductive V where
  | int (n : Nat) | ptr (p : Ptr) | fn (f : String) | unset | pub | sec
instance : Inhabited V := ⟨.unset⟩
def V.toA : V → A Val | .int n => .known (.int n) | .ptr p => .known (.ptr p) | .fn f => .known (.fn f) | .unset => .known .unset | .pub => .pub | .sec => .sec
def V.of : Val → V | .int n => .int n | .ptr p => .ptr p | .fn f => .fn f | .unset => .unset
def V.ofA : A Val → V | .known v => .of v | .pub => .pub | .sec => .sec
def V.outlive (b : Nat) : V → V | .ptr p => bif Nat.blt p.blk b then .ptr p else .unset | v => v
def V.open : V → Bool | .sec => false | _ => true
def V.level (c : Bool) : V := bif c then .pub else .sec

structure Blk where
  size : Nat
  writable : Bool
  align : Nat
  t : Seg Word
  deriving Inhabited

namespace Blk
def words (B : Blk) : Nat := Nat.shiftRight (Nat.add B.size 7) 3
def cell (B : Blk) (o : Nat) : A Cell := bif Nat.blt o B.size then (B.t.get (Nat.shiftRight o 3)).cell (Nat.land o 7) else .sec
def read (B : Blk) : Nat → Nat → List (A Cell)
  | _, 0 => []
  | o, n + 1 => B.cell o :: B.read (Nat.succ o) n
def setCell (B : Blk) (o : Nat) (x : A Cell) : Blk :=
  bif Nat.blt o B.size then { B with t := B.t.set (Nat.shiftRight o 3) (pack ((B.t.get (Nat.shiftRight o 3)).cells.set (Nat.land o 7) x)) 0 B.words } else B
def write : Blk → Nat → List (A Cell) → Blk
  | B, _, [] => B
  | B, o, x :: r => write (B.setCell o x) (Nat.succ o) r
/-- n cells x from o on; w is eight of them. -/
def fill (B : Blk) (o n : Nat) (x : A Cell) (w : Word) : Blk :=
  let a := Nat.shiftRight (Nat.add o 7) 3
  let b := Nat.shiftRight (Nat.add o n) 3
  bif Nat.blt a b then
    (write { B with t := B.t.paste a b (fun _ _ => .leaf w) 0 B.words } o (.replicate (Nat.sub (Nat.mul 8 a) o) x)).write (Nat.mul 8 b) (.replicate (Nat.sub (Nat.add o n) (Nat.mul 8 b)) x)
  else B.write o (.replicate n x)
/-- q holds of the n cells from o on; p says so of eight. -/
def all (B : Blk) (q : A Cell → Bool) (p : Word → Bool) (o n : Nat) : Bool :=
  let a := Nat.shiftRight (Nat.add o 7) 3
  let b := Nat.shiftRight (Nat.add o n) 3
  bif Nat.blt a b && Nat.ble (Nat.add o n) B.size then
    (B.read o (Nat.sub (Nat.mul 8 a) o)).all q && B.t.all p a b && (B.read (Nat.mul 8 b) (Nat.sub (Nat.add o n) (Nat.mul 8 b))).all q
  else (B.read o n).all q
/-- n cells of C from s on come to d; zeros at the end go at once. -/
def copy (B C : Blk) (d s n : Nat) : Blk :=
  bif Nat.beq (Nat.land (Nat.lor d s) 7) 0 && Nat.ble 8 n then
    let (i, j, k) := (Nat.shiftRight d 3, Nat.shiftRight s 3, Nat.shiftRight n 3)
    write { B with t := B.t.paste i (Nat.add i k) (fun x y => C.t.move j i (Nat.sub (Nat.add x j) i) (Nat.sub (Nat.add y j) i)) 0 B.words }
      (Nat.add d (Nat.mul 8 k)) (C.read (Nat.add s (Nat.mul 8 k)) (Nat.land n 7))
  else force (Nat.sub (Nat.mul 8 (C.t.busy Word.zero (Nat.shiftRight s 3) (Nat.shiftRight (Nat.add s n) 3))) s) fun k =>
    bif Nat.blt (Nat.add k 64) n && C.all isZero Word.zero (Nat.add s k) (Nat.sub n k) then (B.write d (C.read s k)).fill (Nat.add d k) (Nat.sub n k) (.known (.byte 0)) (.num 0)
    else B.write d (C.read s n)
def load8 (B : Blk) (o : Nat) : Option V :=
  match B.t.get (Nat.shiftRight o 3) with
  | .num x => some (.int (Nat.mod x 18446744073709551616))
  | .val v => some (.of v)
  | .pub => some .pub | .sec => some .sec | .unset => none
  | _ => (loaded (B.read o 8)).map .ofA
def load (B : Blk) (o n : Nat) : Option V :=
  bif Nat.ble (Nat.add (Nat.land o 7) n) 8 && Nat.blt 0 n then
    match B.t.get (Nat.shiftRight o 3) with
    | .num x => some (.int (Nat.mod (Nat.shiftRight x (Nat.mul 8 (Nat.land o 7))) (Nat.pow 256 n)))
    | .pub => some .pub | .sec => some .sec
    | .few x mask => bif Nat.beq (Nat.land (Nat.shiftRight mask (Nat.land o 7)) (Nat.pred (Nat.pow 2 n))) (Nat.pred (Nat.pow 2 n)) then
        some (.int (Nat.mod (Nat.shiftRight x (Nat.mul 8 (Nat.land o 7))) (Nat.pow 256 n))) else none
    | _ => (loaded (B.read o n)).map .ofA
  else (loaded (B.read o n)).map .ofA
/-- The number of n bytes. -/
def number (B : Blk) (o n : Nat) : Option V :=
  bif Nat.ble (Nat.add (Nat.land o 7) n) 8 && Nat.blt 0 n && (B.t.get (Nat.shiftRight o 3)).even then
    match B.t.get (Nat.shiftRight o 3) with
    | .num x => some (.int (Nat.mod (Nat.shiftRight x (Nat.mul 8 (Nat.land o 7))) (Nat.pow 256 n)))
    | .pub => some .pub
    | _ => some .sec
  else match bytesOf (B.read o n) with | some x => some (.int x) | none => some (bif (B.read o n).all A.open then .pub else .sec)
def put (B : Blk) (o : Nat) (w : Word) : Blk := { B with t := B.t.set (Nat.shiftRight o 3) w 0 B.words }
def store8 (B : Blk) (o : Nat) : V → Option Blk
  | .int x => some (B.put o (.num x)) | .ptr p => some (B.put o (.val (.ptr p))) | .fn f => some (B.put o (.val (.fn f)))
  | .unset => none | .pub => some (B.put o .pub) | .sec => some (B.put o .sec)
/-- y with the n bits of x from bit s on -/
def splice (y x s n : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.mod y (Nat.pow 2 s)) (Nat.shiftLeft (Nat.mod x (Nat.pow 2 n)) s)) (Nat.shiftLeft (Nat.shiftRight y (Nat.add s n)) (Nat.add s n))
def into (B : Blk) (o n x y mask : Nat) : Blk :=
  force (splice y x (Nat.mul 8 (Nat.land o 7)) (Nat.mul 8 n)) fun z => force (splice mask 255 (Nat.land o 7) n) fun k => B.put o (bif Nat.beq k 255 then .num z else .few z k)
def store (B : Blk) (o n : Nat) (v : V) : Option Blk :=
  match v with
  | .int x => bif Nat.ble (Nat.add (Nat.land o 7) n) 8 && Nat.blt o B.size then
      match B.t.get (Nat.shiftRight o 3) with
      | .num y => some (B.into o n x y 255)
      | .unset => some (B.into o n x 0 0)
      | .few y mask => some (B.into o n x y mask)
      | _ => (stored n (.known (.int x))).map (B.write o)
    else (stored n (.known (.int x))).map (B.write o)
  | v => (stored n v.toA).map (B.write o)
/-- The tests of an access. -/
def ok (B : Blk) (p : Ptr) (n al : Nat) : Bool :=
  Nat.ble p.lo p.off && Nat.ble (Nat.add p.off n) p.hi && Nat.ble p.hi B.size && Nat.beq (Nat.mod B.align al) 0 && Nat.beq (Nat.mod p.off al) 0
def ok8 (B : Blk) (p : Ptr) : Bool :=
  bif Nat.ble p.lo p.off then bif Nat.ble (Nat.add p.off 8) p.hi then bif Nat.ble p.hi B.size then Nat.beq (Nat.land (Nat.lor B.align p.off) 7) 0 else false else false else false
end Blk

/-- A function that the kernel computes once. -/
structure Once (α : Type) where
  run : α

structure Oct (α : Type) where
  (a b c d e f g h : α)
namespace Oct
variable {α ρ : Type}
def all (x : α) : Oct α := ⟨x, x, x, x, x, x, x, x⟩
def map (k : α → α) : Oct α → Oct α | ⟨a, b, c, d, e, f, g, h⟩ => ⟨k a, k b, k c, k d, k e, k f, k g, k h⟩
def get : Nat → Once (Oct α → α)
  | 0 => ⟨fun t => t.a⟩
  | 1 => ⟨fun t => t.b⟩
  | 2 => ⟨fun t => t.c⟩
  | 3 => ⟨fun t => t.d⟩
  | 4 => ⟨fun t => t.e⟩
  | 5 => ⟨fun t => t.f⟩
  | 6 => ⟨fun t => t.g⟩
  | _ => ⟨fun t => t.h⟩
def set : Nat → Once (α → Oct α → (Oct α → ρ) → ρ)
  | 0 => ⟨fun x t k => match t with | ⟨_, b, c, d, e, f, g, h⟩ => k ⟨x, b, c, d, e, f, g, h⟩⟩
  | 1 => ⟨fun x t k => match t with | ⟨a, _, c, d, e, f, g, h⟩ => k ⟨a, x, c, d, e, f, g, h⟩⟩
  | 2 => ⟨fun x t k => match t with | ⟨a, b, _, d, e, f, g, h⟩ => k ⟨a, b, x, d, e, f, g, h⟩⟩
  | 3 => ⟨fun x t k => match t with | ⟨a, b, c, _, e, f, g, h⟩ => k ⟨a, b, c, x, e, f, g, h⟩⟩
  | 4 => ⟨fun x t k => match t with | ⟨a, b, c, d, _, f, g, h⟩ => k ⟨a, b, c, d, x, f, g, h⟩⟩
  | 5 => ⟨fun x t k => match t with | ⟨a, b, c, d, e, _, g, h⟩ => k ⟨a, b, c, d, e, x, g, h⟩⟩
  | 6 => ⟨fun x t k => match t with | ⟨a, b, c, d, e, f, _, h⟩ => k ⟨a, b, c, d, e, f, x, h⟩⟩
  | _ => ⟨fun x t k => match t with | ⟨a, b, c, d, e, f, g, _⟩ => k ⟨a, b, c, d, e, f, g, x⟩⟩
def change : Nat → Once ((α → (α → ρ) → ρ) → Oct α → (Oct α → ρ) → ρ)
  | 0 => ⟨fun m t k => match t with | ⟨a, b, c, d, e, f, g, h⟩ => m a fun x => k ⟨x, b, c, d, e, f, g, h⟩⟩
  | 1 => ⟨fun m t k => match t with | ⟨a, b, c, d, e, f, g, h⟩ => m b fun x => k ⟨a, x, c, d, e, f, g, h⟩⟩
  | 2 => ⟨fun m t k => match t with | ⟨a, b, c, d, e, f, g, h⟩ => m c fun x => k ⟨a, b, x, d, e, f, g, h⟩⟩
  | 3 => ⟨fun m t k => match t with | ⟨a, b, c, d, e, f, g, h⟩ => m d fun x => k ⟨a, b, c, x, e, f, g, h⟩⟩
  | 4 => ⟨fun m t k => match t with | ⟨a, b, c, d, e, f, g, h⟩ => m e fun x => k ⟨a, b, c, d, x, f, g, h⟩⟩
  | 5 => ⟨fun m t k => match t with | ⟨a, b, c, d, e, f, g, h⟩ => m f fun x => k ⟨a, b, c, d, e, x, g, h⟩⟩
  | 6 => ⟨fun m t k => match t with | ⟨a, b, c, d, e, f, g, h⟩ => m g fun x => k ⟨a, b, c, d, e, f, x, h⟩⟩
  | _ => ⟨fun m t k => match t with | ⟨a, b, c, d, e, f, g, h⟩ => m h fun x => k ⟨a, b, c, d, e, f, g, x⟩⟩
end Oct

section
/-- 8, 64, 512 and 4096 values. -/
structure Many (α : Type) where
  a : Oct α
  b : Oct (Oct α)
  c : Oct (Oct (Oct α))
  d : Oct (Oct (Oct (Oct α)))
variable {α : Type} [Inhabited α]
def Many.nil : Many α := ⟨.all default, .all (.all default), .all (.all (.all default)), .all (.all (.all (.all default)))⟩
def digit (k i : Nat) : Nat := Nat.land (Nat.shiftRight k (Nat.mul 3 i)) 7
def getter (x : Nat) : Once (Many α → α) :=
  bif Nat.blt x 8 then ⟨fun t => (Oct.get x).run t.a⟩ else
  bif Nat.blt x 72 then ⟨fun t => (Oct.get (digit (Nat.sub x 8) 0)).run ((Oct.get (digit (Nat.sub x 8) 1)).run t.b)⟩ else
  bif Nat.blt x 584 then ⟨fun t => (Oct.get (digit (Nat.sub x 72) 0)).run ((Oct.get (digit (Nat.sub x 72) 1)).run ((Oct.get (digit (Nat.sub x 72) 2)).run t.c))⟩ else
  bif Nat.blt x 4680 then ⟨fun t => (Oct.get (digit (Nat.sub x 584) 0)).run ((Oct.get (digit (Nat.sub x 584) 1)).run ((Oct.get (digit (Nat.sub x 584) 2)).run ((Oct.get (digit (Nat.sub x 584) 3)).run t.d)))⟩
  else ⟨fun _ => default⟩
def setter {ρ : Type} (x : Nat) : Once (α → Many α → (Many α → ρ) → ρ) :=
  bif Nat.blt x 8 then ⟨fun v t k => match t with | ⟨a, b, c, d⟩ => (Oct.set x).run v a fun a => k ⟨a, b, c, d⟩⟩ else
  bif Nat.blt x 72 then ⟨fun v t k => match t with
    | ⟨a, b, c, d⟩ => (Oct.change (digit (Nat.sub x 8) 1)).run ((Oct.set (digit (Nat.sub x 8) 0)).run v) b fun b => k ⟨a, b, c, d⟩⟩ else
  bif Nat.blt x 584 then ⟨fun v t k => match t with
    | ⟨a, b, c, d⟩ => (Oct.change (digit (Nat.sub x 72) 2)).run ((Oct.change (digit (Nat.sub x 72) 1)).run ((Oct.set (digit (Nat.sub x 72) 0)).run v)) c fun c => k ⟨a, b, c, d⟩⟩ else
  bif Nat.blt x 4680 then ⟨fun v t k => match t with
    | ⟨a, b, c, d⟩ => (Oct.change (digit (Nat.sub x 584) 3)).run ((Oct.change (digit (Nat.sub x 584) 2)).run ((Oct.change (digit (Nat.sub x 584) 1)).run ((Oct.set (digit (Nat.sub x 584) 0)).run v))) d fun d => k ⟨a, b, c, d⟩⟩
  else ⟨fun _ t k => k t⟩
def Many.get (t : Many α) (x : Nat) : α := (getter x).run t
def Many.set (t : Many α) (x : Nat) (v : α) : Many α := (setter x).run v t id
/-- f on the first n at least. -/
def Many.map (f : α → α) (n : Nat) : Many α → Many α
  | ⟨a, b, c, d⟩ => ⟨a.map f, bif Nat.ble n 8 then b else b.map (·.map f), bif Nat.ble n 72 then c else c.map (·.map (·.map f)), bif Nat.ble n 584 then d else d.map (·.map (·.map (·.map f)))⟩

end
abbrev Vars := Many V

/-- At most so many objects live at once. -/
def room : Nat := 4680

structure Heap where
  top : Nat
  t : Many Blk
def Heap.get (h : Heap) (b : Nat) : Option Blk := bif Nat.blt b h.top then some ((getter b).run h.t) else none
def Heap.set (h : Heap) (b : Nat) (B : Blk) : Heap := ⟨h.top, h.t.set b B⟩

structure S where
  nv : Nat
  vars : Vars
  heap : Heap

/-! ## Numbers -/


section
variable {ρ : Type}
def slowly (o : Op) (t : Ty) (a b : Nat) (k : Nat → Option ρ) : Option ρ := match o.eval t a b with | some r => force r k | none => none
def fitting (o : Op) (t : Ty) (f : Nat → Nat → Nat) : Once (Nat → Nat → (Nat → Option ρ) → Option ρ) :=
  bif t.wraps then ⟨fun a b k => k (Nat.mod (f a b) (Nat.pow 2 t.bits))⟩
  else ⟨fun a b k => force (f a b) fun r => bif Nat.blt r (Nat.pow 2 (Nat.pred t.bits)) then k r else slowly o t a b k⟩
/-- For patterns that stand for themselves. -/
def plainOp (o : Op) (t : Ty) : Once (Nat → Nat → (Nat → Option ρ) → Option ρ) :=
  match o with
  | .add => fitting o t Nat.add
  | .mul => fitting o t Nat.mul
  | .sub => ⟨fun a b k => bif Nat.ble b a then (fitting o t Nat.sub).run a b k else slowly o t a b k⟩
  | .shl => ⟨fun a b k => bif Nat.blt b t.bits then (fitting o t Nat.shiftLeft).run a b k else none⟩
  | .shr => ⟨fun a b k => bif Nat.blt b t.bits then k (Nat.mod (Nat.shiftRight a b) (Nat.pow 2 t.bits)) else none⟩
  | .lt => ⟨fun a b k => bif Nat.blt a b then k 1 else k 0⟩ | .le => ⟨fun a b k => bif Nat.ble a b then k 1 else k 0⟩
  | .gt => ⟨fun a b k => bif Nat.blt b a then k 1 else k 0⟩ | .ge => ⟨fun a b k => bif Nat.ble b a then k 1 else k 0⟩
  | o => ⟨slowly o t⟩
def opOf (o : Op) (t : Ty) : Once (Nat → Nat → (Nat → Option ρ) → Option ρ) :=
  match o with
  | .and => ⟨fun a b k => k (Nat.land a b)⟩ | .or => ⟨fun a b k => k (Nat.lor a b)⟩ | .xor => ⟨fun a b k => k (Nat.xor a b)⟩
  | .eq => ⟨fun a b k => bif Nat.beq a b then k 1 else k 0⟩ | .ne => ⟨fun a b k => bif Nat.beq a b then k 0 else k 1⟩
  | o => bif Nat.beq t.bits 0 then ⟨slowly o t⟩ else bif t.signed then ⟨fun a b k => bif Nat.blt (Nat.lor a b) (Nat.pow 2 (Nat.pred t.bits)) then (plainOp o t).run a b k else slowly o t a b k⟩
    else plainOp o t
/-- With the second operand known. -/
def opBy (o : Op) (t : Ty) (b : Nat) : Once (Nat → (Nat → Option ρ) → Option ρ) :=
  match o with
  | .shr => bif !t.signed && Nat.blt b t.bits then ⟨fun a k => k (Nat.mod (Nat.shiftRight a b) (Nat.pow 2 t.bits))⟩ else ⟨fun a => (opOf o t).run a b⟩
  | .shl => bif !t.signed && t.wraps && Nat.blt b t.bits then ⟨fun a k => k (Nat.mod (Nat.shiftLeft a b) (Nat.pow 2 t.bits))⟩ else ⟨fun a => (opOf o t).run a b⟩
  | o => ⟨fun a => (opOf o t).run a b⟩
def castOf (s t : Ty) : Once (Nat → Nat) :=
  bif s.signed then ⟨fun a => bif Nat.blt (Nat.mul 2 a) (Nat.pow 2 s.bits) then Nat.mod a (Nat.pow 2 t.bits) else t.pat (s.val a)⟩ else ⟨fun a => Nat.mod a (Nat.pow 2 t.bits)⟩
def farther (size : Int) (t : Ty) (o i : Nat) (k : Nat → Option ρ) : Option ρ := match o + size * t.val i with | .ofNat o => force o k | _ => none
def stepOf (size : Int) (t : Ty) : Once (Nat → Nat → (Nat → Option ρ) → Option ρ) :=
  match size with
  | .ofNat n => bif t.signed then ⟨fun o i k => bif Nat.blt (Nat.mul 2 i) (Nat.pow 2 t.bits) then force (Nat.add o (Nat.mul n i)) k else farther size t o i k⟩
      else ⟨fun o i k => force (Nat.add o (Nat.mul n i)) k⟩
  | size => ⟨farther size t⟩
end

/-! ## Operations -/

/-- In steps, in one step, as showWords, or as fromBytes. -/
inductive How | steps | once | shows | bytes
/-- look: a function with the way to run it, or one outside; out: what those outside do. -/
structure Env where
  strict : Bool
  nD : Nat
  look : String → Option (Option (Func × How))
  out : String → List Val → Heap → Option (V × Heap)
  fin : V → Heap → Bool

inductive Kind | nat | place | value | any
/-- What the language asks of an operand. -/
def Kind.ok : Kind → Val → Bool
  | .nat, .int _ | .place, .ptr _ | .any, _ => true
  | .value, .unset => false | .value, _ => true
  | _, _ => false

inductive Head
  | set (x : Nat) | bin (o : Op) (t : Ty) | cast (s t : Ty) | step (size : Int) (t : Ty) | narrow | span | load (n : Nat) | store (n : Nat) | probe (n : Nat)
  | copy (over : Bool) | fill | apart | alloca | ret | call (f : String)

/-- What is left to do with a value. -/
inductive Frame (ν σ : Type) where
  | ops (h : Head) (k : Kind) (done : List ν) (todo : List (Kind × Code))
  | seq (b : Code) | ite (a b : Code) | fn (args : Code) | body (b next : Code) | next (b next : Code)
  | scope (b : Nat) | back (b : Nat) (old : σ)

abbrev Fr := Frame (V) (Nat × Vars)
/-- Code to run, whether to try it in one step, what follows, and the state; both ways of a test; the end. -/
inductive Next where
  | run (c : Code) (try' : Bool) (K : List Fr) (s : S) | fork (a b : Code) (K : List Fr) (s : S) | last
/-- With the ways that are left. -/
inductive G where
  | run (c : Code) (try' : Bool) (K : List Fr) (s : S) (ways : List (Code × List Fr × S))
  | done

inductive Res | ok (v : V) | brk | cont | ret (v : V)
def Res.closed (b : Nat) : Res → Res | .ok v => .ok (v.outlive b) | .ret v => .ret (v.outlive b) | r => r
abbrev Go := V → S → Option Next
abbrev R := Go → Option Next

section
variable (E : Env)

def passes : Kind → V → Bool
  | _, .pub | _, .sec => !E.strict
  | .nat, .int _ | .place, .ptr _ | .any, _ => true
  | .value, .unset => false | .value, _ => true
  | _, _ => false
def setA (x : Nat) (v : V) (s : S) : R := fun go => bif Nat.blt x s.nv then (setter x).run v s.vars fun t => go v { s with vars := t } else none
def unknown (o : Op) (a b : V) (s : S) : R := fun go => bif !E.strict && hides o a.toA b.toA then go (.level (a.open && b.open)) s else none
def binA (o : Op) (t : Ty) (a b : V) (s : S) : R := fun go =>
  match a with
  | .int x => match b with
    | .int y => (opOf o t).run x y fun r => force r fun r => go (.int r) s
    | b => unknown E o (.int x) b s go
  | a => unknown E o a b s go
def castA (f t : Ty) (a : V) (s : S) : R := fun go =>
  match a with
  | .int x => force ((castOf f t).run x) fun r => go (.int r) s
  | a => bif E.strict then none else go (.level a.open) s
def stepA (size : Int) (t : Ty) (p i : V) (s : S) : R := fun go =>
  match p with
  | .ptr p => match i with
    | .int i => (stepOf size t).run p.off i fun o => bif Nat.ble p.lo o then bif Nat.ble o p.hi then go (.ptr ⟨p.blk, p.lo, p.hi, o⟩) s else none else none
    | _ => none
  | _ => none
def narrowA (p n : V) (s : S) : R := fun go =>
  match p with
  | .ptr p => match n with
    | .int n => force (Nat.add p.off n) fun hi => bif Nat.ble p.lo p.off then bif Nat.ble hi p.hi then go (.ptr ⟨p.blk, p.off, hi, p.off⟩) s else none else none
    | _ => none
  | _ => none
def spanA (p : V) (s : S) : R := fun go => match p with | .ptr p => force (Nat.sub p.hi p.off) fun r => go (.int r) s | _ => none
def sure (r : Option V) (s : S) : R := fun go =>
  match r with
  | some (.int n) => force n fun n => go (.int n) s
  | some .pub => bif E.strict then none else go .pub s
  | some .sec => bif E.strict then none else go .sec s
  | some v => go v s
  | none => none
def reading (n : Nat) : Once (Blk → Ptr → Option V) :=
  bif Nat.beq n 8 then ⟨fun B p => bif B.ok8 p then B.load8 p.off else none⟩ else ⟨fun B p => bif B.ok p n n then B.load p.off n else none⟩
def loadA (n : Nat) (p : V) (s : S) : R := fun go =>
  match p with
  | .ptr p => bif Nat.blt p.blk s.heap.top then sure E ((reading n).run ((getter p.blk).run s.heap.t) p) s go else none
  | _ => none
def keeps (b : Nat) : V → Bool | .ptr p => Nat.ble p.blk b | .pub | .sec => !E.strict | _ => true
def writing (n : Nat) : Once (Blk → Ptr → V → Option Blk) :=
  bif Nat.beq n 8 then ⟨fun B p v => bif B.ok8 p then B.store8 p.off v else none⟩ else ⟨fun B p v => bif B.ok p n n then B.store p.off n v else none⟩
def storeA (n : Nat) (p v : V) (s : S) : R := fun go =>
  match p with
  | .ptr ⟨b, lo, hi, off⟩ => match s with
    | ⟨nv, vars, top, heap⟩ => bif Nat.blt b top then match (getter b).run heap with
      | ⟨size, w, al, t⟩ => bif w && keeps E b v then match (writing n).run ⟨size, w, al, t⟩ ⟨b, lo, hi, off⟩ v with
        | some B => (setter b).run B heap fun t => go v ⟨nv, vars, top, t⟩
        | none => none else none else none
  | _ => none
def probeA (n : Nat) (p : V) (s : S) : R := fun go =>
  match p with
  | .ptr p => match s.heap.get p.blk with
    | some B => bif B.ok p n n then go .unset s else none
    | none => none
  | _ => none
def copyA (over : Bool) (d p n : V) (s : S) : R := fun go =>
  match d, p, n with
  | .ptr d, .ptr p, .int n => match s.heap.get d.blk, s.heap.get p.blk with
    | some B, some C => bif (over || d.apart n p n) && B.ok d n 1 && B.writable && C.ok p n 1 && (!E.strict || C.all (older (Nat.succ d.blk)) (Word.older (Nat.succ d.blk)) p.off n) then
        go (.ptr d) { s with heap := s.heap.set d.blk (B.copy C d.off p.off n) } else none
    | _, _ => none
  | _, _, _ => none
def eight : V → Word | .int x => .num (Nat.mul (Nat.mod x 256) 0x0101010101010101) | .sec => .sec | _ => .pub
def fillA (d v n : V) (s : S) : R := fun go =>
  match d, n with
  | .ptr d, .int n => match s.heap.get d.blk with
    | some B => bif B.ok d n 1 && B.writable && passes E .nat v then go (.ptr d) { s with heap := s.heap.set d.blk (B.fill d.off n (byte v.toA) (eight v)) } else none
    | none => none
  | _, _ => none
def apartA (p n q k : V) (s : S) : R := fun go =>
  match p, n, q, k with
  | .ptr p, .int n, .ptr q, .int k => bif p.apart n q k then go .unset s else none
  | _, _, _, _ => bif E.strict then none else go .unset s
def born (n al : Nat) (s : S) : R := fun go =>
  bif Nat.blt s.heap.top room && Nat.ble E.nD s.heap.top then
    force (Nat.succ s.heap.top) fun top => go (.ptr ⟨s.heap.top, 0, n, 0⟩) { s with heap := ⟨top, s.heap.t.set s.heap.top ⟨n, true, al, bif Nat.ble n 65536 then .leaf .unset else .split 32 (.split 1 (.leaf .unset) (.leaf .unset)) (.split 2048 (.split 160 (.leaf .unset) (.leaf .unset)) (.leaf .unset))⟩⟩ } else none
def allocaA (n : V) (s : S) : R := fun go => match n with | .int n => born E n 16 s go | _ => none

def apply : Head → List V → S → R
  | .set x, [v] => setA x v
  | .bin o t, [b, a] => binA E o t a b
  | .cast f t, [a] => castA E f t a
  | .step k t, [i, p] => stepA k t p i
  | .narrow, [n, p] => narrowA p n
  | .span, [p] => spanA p
  | .load n, [p] => loadA E n p
  | .store n, [v, p] => storeA E n p v
  | .probe n, [p] => probeA n p
  | .copy o, [n, p, d] => copyA E o d p n
  | .fill, [n, v, d] => fillA E d v n
  | .apart, [k, q, n, p] => apartA E p n q k
  | .alloca, [n] => allocaA E n
  | _, _ => fun _ _ => none

/-- The arguments, the last first, as variables. -/
def bound {ρ : Type} : Nat → Once (List V → (Vars → Option ρ) → Option ρ)
  | 0 => ⟨fun l k => match l with | [] => k .nil | _ => none⟩
  | n + 1 => ⟨fun l k => match l with | a :: r => (bound n).run r fun t => (setter n).run a t k | [] => none⟩
def bound' {ρ : Type} : Nat → Once (List V → (Vars → Option ρ) → Option ρ)
  | 1 => ⟨fun l k => match l with | [a] => k ⟨⟨a, .unset, .unset, .unset, .unset, .unset, .unset, .unset⟩, Many.nil.b, Many.nil.c, Many.nil.d⟩ | _ => none⟩
  | 2 => ⟨fun l k => match l with | [b, a] => k ⟨⟨a, b, .unset, .unset, .unset, .unset, .unset, .unset⟩, Many.nil.b, Many.nil.c, Many.nil.d⟩ | _ => none⟩
  | 3 => ⟨fun l k => match l with | [c, b, a] => k ⟨⟨a, b, c, .unset, .unset, .unset, .unset, .unset⟩, Many.nil.b, Many.nil.c, Many.nil.d⟩ | _ => none⟩
  | 4 => ⟨fun l k => match l with | [d, c, b, a] => k ⟨⟨a, b, c, d, .unset, .unset, .unset, .unset⟩, Many.nil.b, Many.nil.c, Many.nil.d⟩ | _ => none⟩
  | 5 => ⟨fun l k => match l with | [e, d, c, b, a] => k ⟨⟨a, b, c, d, e, .unset, .unset, .unset⟩, Many.nil.b, Many.nil.c, Many.nil.d⟩ | _ => none⟩
  | 6 => ⟨fun l k => match l with | [f, e, d, c, b, a] => k ⟨⟨a, b, c, d, e, f, .unset, .unset⟩, Many.nil.b, Many.nil.c, Many.nil.d⟩ | _ => none⟩
  | 7 => ⟨fun l k => match l with | [g, f, e, d, c, b, a] => k ⟨⟨a, b, c, d, e, f, g, .unset⟩, Many.nil.b, Many.nil.c, Many.nil.d⟩ | _ => none⟩
  | 8 => ⟨fun l k => match l with | [h, g, f, e, d, c, b, a] => k ⟨⟨a, b, c, d, e, f, g, h⟩, Many.nil.b, Many.nil.c, Many.nil.d⟩ | _ => none⟩
  | n => bound n
def enter (F : Func) : Once (List V → S → (S → Option Next) → Option Next) :=
  bif Nat.ble F.params F.vars && Nat.ble F.vars 4680 then ⟨fun args s k => (bound' F.params).run args fun t => k ⟨F.vars, t, s.heap⟩⟩ else ⟨fun _ _ _ => none⟩
def shrunk (h : Heap) (b : Nat) : Heap := bif Nat.ble b h.top then ⟨b, h.t⟩ else h

/-- Code as an expression, and as a list of arguments. -/
structure Quick where
  ev : S → R
  args : String → List V → S → R
def fixed : Code → Option Nat
  | .num n => some n
  | .bin o t a b => match fixed a with
    | some x => match fixed b with | some y => (opOf o t).run x y some | none => none
    | none => none
  | _ => none
def only (ev : S → R) : Quick := ⟨ev, fun _ _ _ _ => none⟩

abbrev GoN := Nat → S → Option Next
/-- num has one way on for numbers and one for other values. -/
structure Swift where
  ev : S → R
  num : S → GoN → Go → Option Next
  args : String → List V → S → R
def sorted (kn : GoN) (kv : Go) : Go := fun v s => match v with
  | .int n => kn n s | .ptr p => kv (.ptr p) s | .fn f => kv (.fn f) s | .unset => kv .unset s | .pub => kv .pub s | .sec => kv .sec s
def plain (ev : S → R) : Swift := ⟨ev, fun s kn kv => ev s (sorted kn kv), fun _ _ _ _ => none⟩
def numeric (num : S → GoN → Go → Option Next) : Swift := ⟨fun s go => num s (fun n s => force n fun n => go (.int n) s) go, num, fun _ _ _ _ => none⟩
def numeral (n : Nat) : Swift := ⟨fun s go => go (.int n) s, fun s kn _ => kn n s, fun _ _ _ _ => none⟩
def binB (o : Op) (t : Ty) (kn : GoN) (kv : Go) (b a : V) (s : S) : Option Next := binA E o t a b s (sorted kn kv)
def placed (k : S → Option Next) : Go := fun v s => match v with | .int _ | .ptr _ | .fn _ => k s | .unset | .pub | .sec => none
def word (p : V) (s : S) (kn : GoN) (kv : Go) : Option Next :=
  match p with
  | .ptr ⟨b, lo, hi, off⟩ => bif Nat.blt b s.heap.top then match (getter b).run s.heap.t with
    | ⟨size, w, al, t⟩ => bif Blk.ok8 ⟨size, w, al, t⟩ ⟨b, lo, hi, off⟩ then match t.get (Nat.shiftRight off 3) with
      | .num x => kn (Nat.mod x 18446744073709551616) s
      | _ => sure E (Blk.load8 ⟨size, w, al, t⟩ off) s (sorted kn kv) else none else none
  | _ => none

section
variable (call : String → Once (List V → S → R))
/-- Code without jumps, loops, objects and tests of what is not known, in one step. -/
def quick : Code → Quick
  | .unset => only fun s go => go .unset s
  | .num n => only fun s go => go (.int n) s
  | .fn f => only fun s go => go (.fn f) s
  | .glob g => only fun s go => bif Nat.blt g E.nD then match s.heap.get g with | some B => go (.ptr ⟨g, 0, B.size, 0⟩) s | none => none else none
  | .get x => only fun s go => match (getter x).run s.vars with
    | .unset => none
    | .pub => bif E.strict then none else go .pub s
    | .sec => bif E.strict then none else go .sec s
    | v => go v s
  | .set x e => only fun s go => (quick e).ev s fun v s => setA x v s go
  | .bin o t a b => match fixed (.bin o t a b) with
    | some n => only fun s go => go (.int n) s
    | none => only fun s go => (quick a).ev s fun a s => (quick b).ev s fun b s => binA E o t a b s go
  | .cast f t a => only fun s go => (quick a).ev s fun a s => castA E f t a s go
  | .step k t p i => only fun s go => (quick p).ev s fun p s => (quick i).ev s fun i s => stepA k t p i s go
  | .narrow p n => only fun s go => (quick p).ev s fun p s => (quick n).ev s fun n s => narrowA p n s go
  | .span p => only fun s go => (quick p).ev s fun p s => spanA p s go
  | .load n p => only fun s go => (quick p).ev s fun p s => loadA E n p s go
  | .store n p v => only fun s go => (quick p).ev s fun p s => (quick v).ev s fun v s => storeA E n p v s go
  | .probe n p => only fun s go => (quick p).ev s fun p s => probeA n p s go
  | .copy o d p n => only fun s go => (quick d).ev s fun d s => (quick p).ev s fun p s => (quick n).ev s fun n s => copyA E o d p n s go
  | .fill d v n => only fun s go => (quick d).ev s fun d s => (quick v).ev s fun v s => (quick n).ev s fun n s => fillA E d v n s go
  | .seq a b => only fun s go => (quick a).ev s fun _ s => (quick b).ev s go
  | .ite c a b => only fun s go => (quick c).ev s fun v s => match v with
    | .int 0 => (quick b).ev s go
    | .unset | .pub | .sec => none
    | _ => (quick a).ev s go
  | .call (.fn f) args => only fun s go => (quick args).args f [] s go
  | .arg a r => ⟨fun _ _ => none, fun f l s go => (quick a).ev s fun v s => match v with
      | .unset => none
      | .pub => bif E.strict then none else (quick r).args f (.pub :: l) s go
      | .sec => bif E.strict then none else (quick r).args f (.sec :: l) s go
      | v => (quick r).args f (v :: l) s go⟩
  | .nil => ⟨fun _ _ => none, fun f l s go => (call f).run l s go⟩
  | _ => only fun _ _ => none

/-- quick, with less work for the kernel: numbers go on as they are, and are computed where they are kept. -/
def swift : Code → Swift
  | .num n => numeral n
  | .get x => ⟨(quick E call (.get x)).ev, fun s kn kv => match (getter x).run s.vars with
      | .int n => kn n s | .ptr p => kv (.ptr p) s | .fn f => kv (.fn f) s | .unset => none
      | .pub => bif E.strict then none else kv .pub s
      | .sec => bif E.strict then none else kv .sec s, fun _ _ _ _ => none⟩
  | .set x e => plain fun s go => (swift e).ev s fun v s => setA x v s go
  | .bin o t a b => match fixed (.bin o t a b) with
    | some n => numeral n
    | none => match fixed b with
      | some y => numeric fun s kn kv => (swift a).num s (fun x s => (opBy o t y).run x fun r => kn r s) (binB E o t kn kv (.int y))
      | none => numeric fun s kn kv => (swift a).num s (fun x s => (swift b).num s (fun y s => (opOf o t).run x y fun r => kn r s) fun y => binB E o t kn kv y (.int x))
          fun x s => (swift b).ev s fun y => binB E o t kn kv y x
  | .cast f t a => numeric fun s kn kv => (swift a).num s (fun x s => kn ((castOf f t).run x) s) fun a s => castA E f t a s (sorted kn kv)
  | .step k t p i => plain fun s go => (swift p).ev s fun p s => (swift i).num s (fun i s => match p with
      | .ptr ⟨b, lo, hi, off⟩ => (stepOf k t).run off i fun o => bif Nat.ble lo o then bif Nat.ble o hi then go (.ptr ⟨b, lo, hi, o⟩) s else none else none
      | _ => none) fun _ _ => none
  | .narrow p n => plain fun s go => (swift p).ev s fun p s => (swift n).num s (fun n s => match p with
      | .ptr ⟨b, lo, top, off⟩ => force (Nat.add off n) fun hi => bif Nat.ble lo off then bif Nat.ble hi top then go (.ptr ⟨b, off, hi, off⟩) s else none else none
      | _ => none) fun _ _ => none
  | .span p => plain fun s go => (swift p).ev s fun p s => spanA p s go
  | .load n p => bif Nat.beq n 8 then numeric fun s kn kv => (swift p).ev s fun p s => word E p s kn kv else plain fun s go => (swift p).ev s fun p s => loadA E n p s go
  | .store n p v => plain fun s go => (swift p).ev s fun p s => (swift v).ev s fun v s => storeA E n p v s go
  | .probe n p => plain fun s go => (swift p).ev s fun p s => probeA n p s go
  | .copy o d p n => plain fun s go => (swift d).ev s fun d s => (swift p).ev s fun p s => (swift n).ev s fun n s => copyA E o d p n s go
  | .fill d v n => plain fun s go => (swift d).ev s fun d s => (swift v).ev s fun v s => (swift n).ev s fun n s => fillA E d v n s go
  | .seq a b => ⟨fun s go => (swift a).ev s fun _ s => (swift b).ev s go, fun s kn kv => (swift a).ev s fun _ s => (swift b).num s kn kv, fun _ _ _ _ => none⟩
  | .ite c a b => ⟨fun s go => (swift c).num s (fun n s => bif Nat.beq n 0 then (swift b).ev s go else (swift a).ev s go) (placed fun s => (swift a).ev s go),
      fun s kn kv => (swift c).num s (fun n s => bif Nat.beq n 0 then (swift b).num s kn kv else (swift a).num s kn kv) (placed fun s => (swift a).num s kn kv), fun _ _ _ _ => none⟩
  | .call (.fn f) args => plain fun s go => (swift args).args f [] s go
  | .arg a r => ⟨fun _ _ => none, fun _ _ _ => none, fun f l s go => (swift a).ev s fun v s => match v with
      | .int n => (swift r).args f (.int n :: l) s go | .ptr p => (swift r).args f (.ptr p :: l) s go | .fn g => (swift r).args f (.fn g :: l) s go | .unset => none
      | .pub => bif E.strict then none else (swift r).args f (.pub :: l) s go
      | .sec => bif E.strict then none else (swift r).args f (.sec :: l) s go⟩
  | .nil => ⟨fun _ _ => none, fun _ _ _ => none, fun f l s go => (call f).run l s go⟩
  | c => plain (quick E call c).ev

/-- The body of a loop that ends in ret at once. -/
def ending : Code → Once (S → R)
  | .seq a b => ⟨fun s go => (swift E call a).ev s fun _ s => (ending b).run s go⟩
  | .ite c a b => ⟨fun s go => (swift E call c).num s (fun n s => bif Nat.beq n 0 then (ending b).run s go else (ending a).run s go) (placed fun s => (ending a).run s go)⟩
  | .ret e => ⟨(swift E call e).ev⟩
  | _ => ⟨fun _ _ => none⟩
def straight : Code → Once (S → R)
  | .loop b _ => ending E call b
  | .seq a b => ⟨fun s go => (swift E call a).ev s fun _ s => (straight b).run s go⟩
  | .ret e => ⟨(swift E call e).ev⟩
  | c => ⟨fun s go => (swift E call c).ev s fun _ s => go .unset s⟩
end

abbrev Called := Once (List V → S → R)
def once (call : String → Called) (F : Func) : Called :=
  ⟨fun args s go => (enter F).run args s fun t => (straight E call F.body).run t fun v t => go (v.outlive s.heap.top) ⟨s.nv, s.vars, shrunk t.heap s.heap.top⟩⟩

/-! The functions of Check/Llvm that find objects, in short.  Where a test fails, they are run as they are written. -/
namespace Short
def b (o : Op) (x y : Code) : Code := .bin o ⟨64, false, true⟩ x y
def step (n : Int) (p i : Code) : Code := .step n ⟨64, false, true⟩ p i
def low (x : Code) : Code := b .and x (.num 4294967295)
def slot : Code := b .and (b .shr (.get 2) (.num 32)) (.num 4095)
def there : Code := b .lt slot (b .and (.load 8 (.get 0)) (.num 4095))
def calls (f : String) : Code := .call (.fn f) (.arg (.get 0) (.arg (.get 1) (.arg (.get 2) .nil)))
def second (i : Nat) : Code := .load 8 (step 8 (.get i) (.num 1))
def timed (x : Code) : Code := b .eq (b .xor x (b .shr (.get 2) (.num 44))) (.num 0)
def own (i : Nat) : Code := timed (b .and (b .shr (second i) (.num 8)) (.num 1048575))
def live (i : Nat) : Code := timed (b .shr (second i) (.num 8))
def size (i : Nat) : Code := b .shr (low (.load 8 (.get i))) (.num 2)
def both (x y : Code) : Code := .ite x y (.num 0)
def entry (g n : Nat) : Func := ⟨3, 4, .seq (.set 3 slot) (.ret (.ite (b .lt (.get 3) (.num n)) (step 16 (.glob g) (.get 3))
  (.seq (.ite there .unset .stop) (step 8 (.get 0) (b .add (.num 32) (b .mul (b .sub (.get 3) (.num n)) (.num 2)))))))⟩
def place (g : Nat) : Func := ⟨3, 4, .seq (.set 3 (calls ".entry")) (.seq (.ite (live 3) .unset (b .div (.call (.fn "undefined") .nil) (.num 3))) (.seq (.set 3 (.load 8 (.get 3)))
  (.ret (step 1 (.narrow (step 1 (.ite (b .and (.get 3) (.num 2)) (.ite (b .and (.get 3) (.num 1)) (.glob (g + 1)) (.glob g)) (.ite (b .and (.get 3) (.num 1)) (.get 1) (.get 0))) (b .shr (.get 3) (.num 32)))
    (b .shr (low (.get 3)) (.num 2))) (low (.get 2))))))⟩
def stays : Func := ⟨5, 6, .ret (both there (.seq (.set 5 (calls ".entry")) (both (own 5) (.seq (.set 5 (b .add (size 5) (.num 1))) (.seq (.set 3 (b .add (low (.get 2)) (.get 3)))
  (both (b .lt (.get 3) (.get 5)) (b .lt (b .add (.get 3) (.get 4)) (.get 5))))))))⟩
def fits : Func := ⟨6, 7, .ret (both there (.seq (.set 6 (calls ".entry")) (.seq (.set 3 (b .add (low (.get 2)) (.get 3)))
  (both (.ite (.get 5) (both (b .eq (b .and (.get 3) (b .sub (b .shl (.num 1) (.get 5)) (.num 1))) (.num 0)) (.ite slot (both (own 6) (b .le (.get 5) (b .and (second 6) (.num 7)))) (.num 1))) (.num 1))
    (.ite (.get 4) (both (live 6) (both (b .le (.get 4) (size 6)) (b .lt (.get 3) (b .add (b .sub (size 6) (.get 4)) (.num 1))))) (.num 1))))))⟩
/-- Watch.guard, whatever it does further if W[28] is set -/
def guard (rest : Code) : Func :=
  let w (j : Nat) := Code.load 8 (step 8 (.get 0) (.num j))
  let no := b .div (w 26) (.num 3)
  ⟨6, 9, .seq (.set 8 (.ite (.get 5) (b .or (w 28) (w 23)) (w 28))) (.seq (.ite (.get 8) (.seq (.set 6 (b .add (.get 2) (.get 3))) (.seq (.set 7 (b .sub (b .shr (.get 6) (.num 32)) (w 27)))
    (.seq (.ite (b .lt (.get 7) (.num 64)) (.ite (b .and (b .shr (.get 8) (.get 7)) (.num 1)) no .unset) .unset)
      (.ite (w 28) rest .unset)))) .unset) (.ret (calls "fastp_at")))⟩
def further : Code → Code
  | .seq _ (.seq (.ite _ (.seq _ (.seq _ (.seq _ (.ite _ c _)))) _) _) => c
  | _ => .unset
/-- The numbers in entry (a search). -/
def numbers : Code → Nat × Nat
  | .seq _ (.ret (.ite (.bin _ _ _ (.num n)) (.step _ _ (.glob g) _) _)) => (g, n)
  | _ => (0, 0)

variable (g n : Nat)
abbrev No := Unit → Option Next
def number (w : Word) (k : Nat → Option Next) (no : No) : Option Next := match w with
  | .num x => k (Nat.mod x 18446744073709551616) | .val _ => no () | .pub => no () | .sec => no () | .unset => no () | .mix _ => no () | .few .. => no ()
def pair (c : Seg Word) (hi i : Nat) (k : Nat → Nat → Option Next) (no : No) : Option Next :=
  bif Nat.ble (Nat.mul 8 (Nat.add i 2)) hi then c.pair i fun x y => number x (fun x => number y (k x) no) no else no ()
/-- The words of W, which begins with its object. -/
def opened (W : V) (h : Heap) (k : Nat → Nat → Seg Word → Option Next) (no : No) : Option Next :=
  match W with
  | .ptr ⟨w, lo, hi, off⟩ => match (getter w).run h.t with
    | ⟨size, _, al, c⟩ => bif Nat.blt w h.top && Nat.ble 256 hi && Nat.ble hi size && Nat.beq (Nat.lor (Nat.lor lo off) (Nat.land al 7)) 0 then k w hi c else no ()
  | _ => no ()
/-- The two words of the entry for the address a. -/
def words (hi : Nat) (c : Seg Word) (a : Nat) (h : Heap) (k : Nat → Nat → Option Next) (no : No) : Option Next :=
  force (Nat.land (Nat.shiftRight a 32) 4095) fun i => number (c.get 0) (fun z => bif Nat.blt i (Nat.land z 4095) && Nat.blt a 18446744073709551616 then
    bif Nat.blt i n then match (getter g).run h.t with
      | ⟨size, _, al, c⟩ => bif Nat.blt g E.nD && Nat.blt g h.top && Nat.beq (Nat.land al 7) 0 then force (Nat.mul 2 i) fun j => pair c size j k no else no ()
    else force (Nat.add 32 (Nat.mul 2 (Nat.sub i n))) fun j => pair c hi j k no else no ()) no
def inside (b hi x a : Nat) (h : Heap) (k : Ptr → Option Next) (no : No) : Option Next :=
  force (Nat.shiftRight x 32) fun lo => force (Nat.add lo (Nat.shiftRight (Nat.land x 4294967295) 2)) fun e => force (Nat.add lo (Nat.land a 4294967295)) fun o =>
    bif Nat.ble e hi && Nat.ble o e && Nat.blt b h.top then k ⟨b, lo, e, o⟩ else no ()
def global (g x a : Nat) (h : Heap) (k : Ptr → Option Next) (no : No) : Option Next := bif Nat.blt g E.nD then inside g ((getter g).run h.t).size x a h k no else no ()
def valued : V → Bool | .int _ | .ptr _ | .fn _ => true | _ => false
def found (w hi : Nat) (c : Seg Word) (a : Nat) (B : V) (h : Heap) (k : Ptr → Option Next) (no : No) : Option Next :=
  words E g n hi c a h (fun x y => bif valued B && Nat.beq (Nat.shiftRight y 8) (Nat.shiftRight a 44) then
    bif Nat.beq (Nat.land x 2) 0 then bif Nat.beq (Nat.land x 1) 0 then inside w hi x a h k no else match B with
      | .ptr ⟨p, lo, e, off⟩ => bif Nat.beq (Nat.lor lo off) 0 then inside p e x a h k no else no ()
      | _ => no ()
    else bif Nat.beq (Nat.land x 1) 0 then global E g x a h k no else global E (Nat.succ g) x a h k no else no ()) no
def placing (slow : Called) : Called := ⟨fun args s go => match args with
  | [.int a, B, W] => opened W s.heap (fun w hi c => found E g n w hi c a B s.heap (fun p => go (.ptr p) s) fun _ => slow.run args s go) fun _ => slow.run args s go
  | _ => slow.run args s go⟩
def guarding (slow : Called) : Called := ⟨fun args s go => match args with
  | [.int write, _, .int o, .int a, B, W] => opened W s.heap (fun w hi c => number (c.get 28) (fun shut => bif Nat.beq shut 0 then
      bif Nat.beq write 0 then found E g n w hi c a B s.heap (fun p => go (.ptr p) s) fun _ => slow.run args s go else number (c.get 23) (fun fixed => number (c.get 27) (fun first =>
        force (Nat.shiftRight (Nat.mod (Nat.add a o) 18446744073709551616) 32) fun i => bif Nat.ble first i && (Nat.ble (Nat.add first 64) i || Nat.beq (Nat.land (Nat.shiftRight fixed (Nat.sub i first)) 1) 0) then
          found E g n w hi c a B s.heap (fun p => go (.ptr p) s) fun _ => slow.run args s go else slow.run args s go) fun _ => slow.run args s go) fun _ => slow.run args s go
      else slow.run args s go) fun _ => slow.run args s go) fun _ => slow.run args s go
  | _ => slow.run args s go⟩
def staying (slow : Called) : Called := ⟨fun args s go => match args with
  | [.int d, .int o, .int a, B, W] => opened W s.heap (fun _ hi c => words E g n hi c a s.heap (fun x y =>
      bif valued B && Nat.beq (Nat.land (Nat.shiftRight y 8) 1048575) (Nat.shiftRight a 44) && Nat.ble (Nat.mod (Nat.add (Nat.land a 4294967295) o) 18446744073709551616) (Nat.shiftRight (Nat.land x 4294967295) 2) &&
        Nat.ble (Nat.mod (Nat.add (Nat.add (Nat.land a 4294967295) o) d) 18446744073709551616) (Nat.shiftRight (Nat.land x 4294967295) 2) then go (.int 1) s else slow.run args s go) fun _ => slow.run args s go) fun _ => slow.run args s go
  | _ => slow.run args s go⟩
def fitting (slow : Called) : Called := ⟨fun args s go => match args with
  | [.int l, .int m, .int o, .int a, B, W] => opened W s.heap (fun _ hi c => words E g n hi c a s.heap (fun x y =>
      bif valued B && Nat.beq (Nat.shiftRight y 8) (Nat.shiftRight a 44) && Nat.ble l (Nat.land y 7) && Nat.beq (Nat.mod (Nat.add (Nat.land a 4294967295) o) (Nat.pow 2 l)) 0 &&
        Nat.ble (Nat.add (Nat.mod (Nat.add (Nat.land a 4294967295) o) 18446744073709551616) m) (Nat.shiftRight (Nat.land x 4294967295) 2) then go (.int 1) s else slow.run args s go) fun _ => slow.run args s go) fun _ => slow.run args s go
  | _ => slow.run args s go⟩
end Short

def Env.once (f : String) (F : Func) : Bool := match E.look f with | some (some (G, .once)) => G == F | _ => false
open Short in
def brief (F : Func) (slow : Called) : Called :=
  match E.look ".entry" with
  | some (some (G, .once)) => match numbers G.body with
    | (g, n) => bif G == entry g n && E.once "fastp_at" (place g) then bif F == place g then placing E g n slow else bif F == Short.guard (further F.body) then guarding E g n slow else
      bif F == stays then staying E g n slow else bif F == fits then Short.fitting E g n slow else slow else slow
  | _ => slow

/-- Calls of the functions that are marked, nested to this depth. -/
def inline : Nat → String → Called
  | 0, _ => ⟨fun _ _ _ => none⟩
  | d + 1, f => match E.look f with
    | some (some (F, .once)) => bif Nat.ble 2 d && ["fastp_at", ".guard", ".stays", ".fits"].contains f then brief E F (once E (inline d) F) else once E (inline d) F
    | some (some (_, .bytes)) => ⟨fun args s go => match args with
      | [.int n, .ptr p] => bif Nat.blt p.blk s.heap.top && Nat.ble n 8 then bif ((getter p.blk).run s.heap.t).ok p n 1 then sure E (((getter p.blk).run s.heap.t).number p.off n) s go else none else none
      | _ => none⟩
    | _ => ⟨fun _ _ _ => none⟩

def fast (c : Code) : Swift := swift E (inline E 6) c
end

/-- The first, or if it fails the second. -/
def first (a : Option Next) (b : Unit → Option Next) : Option Next := match a with | some g => some g | none => b ()

def listed : Code → Option (List (Kind × Code))
  | .nil => some []
  | .arg a r => (listed r).map ((.value, a) :: ·)
  | _ => none

/-- An operation and its operands. -/
def parts : Code → Option (Head × Kind × Code × List (Kind × Code))
  | .set x e => some (.set x, .any, e, [])
  | .bin o t a b => some (.bin o t, .nat, a, [(.nat, b)])
  | .cast s t a => some (.cast s t, .nat, a, [])
  | .step k t p i => some (.step k t, .place, p, [(.nat, i)])
  | .narrow p n => some (.narrow, .place, p, [(.nat, n)])
  | .span p => some (.span, .place, p, [])
  | .load n p => some (.load n, .place, p, [])
  | .store n p v => some (.store n, .place, p, [(.any, v)])
  | .probe n p => some (.probe n, .place, p, [])
  | .copy o d s n => some (.copy o, .place, d, [(.place, s), (.nat, n)])
  | .fill d v n => some (.fill, .place, d, [(.nat, v), (.nat, n)])
  | .apart p n q k => some (.apart, .place, p, [(.nat, n), (.place, q), (.nat, k)])
  | .alloca n => some (.alloca, .nat, n, [])
  | .ret e => some (.ret, .any, e, [])
  | _ => none

section
variable (E : Env)
def branch (v : V) (a b : Code) (K : List Fr) (s : S) : Option Next :=
  match v with
  | .int 0 => some (.run b true K s)
  | .unset | .sec => none
  | .pub => bif E.strict then none else some (.fork a b K s)
  | _ => some (.run a true K s)

def calling (f : String) (args : List V) (K : List Fr) (s : S) (pop : V → S → Option Next) : Option Next :=
  match E.look f with
  | some (some (_, .shows)) => match args with
    | [.int n, .ptr p] => match s.heap.get p.blk with
      | some B => bif Nat.blt n 0x1000000000000 && B.ok p (Nat.mul 8 n) 8 && B.t.all (bif E.strict then Word.number else Word.open) (Nat.shiftRight p.off 3) (Nat.add (Nat.shiftRight p.off 3) n) then pop .unset s else none
      | none => none
    | _ => none
  | some (some (F, _)) => (enter F).run args s fun t => some (.run F.body true (.back s.heap.top (s.nv, s.vars) :: K) t)
  | some none => match args.reverse.mapM (·.toA.get) with
    | some l => match E.out f l s.heap with | some (v, h) => pop v { s with heap := h } | none => none
    | none => none
  | none => none

/-- The arguments at once, then the call. -/
def handing (f : String) : List (Kind × Code) → Once (List V → List Fr → S → Go → Option Next)
  | [] => ⟨fun l K s go => calling E f l K s go⟩
  | (k, a) :: r => ⟨fun l K s go => (fast E a).ev s fun v s => bif passes E k v then (handing f r).run (v :: l) K s go else none⟩
def called (v : V) (args : Code) (K : List Fr) (s : S) (pop : V → S → Option Next) : Option Next :=
  match v, listed args with
  | .fn f, some [] => calling E f [] K s pop
  | .fn f, some ((k, a) :: r) => first ((handing E f ((k, a) :: r)).run [] K s pop) fun _ => some (.run a true (.ops (.call f) k [] r :: K) s)
  | _, _ => none

def pop : List Fr → Res → S → Option Next
  | [], .ok v, s => bif Nat.beq s.nv 0 && E.fin v s.heap then some .last else none
  | [], _, _ => none
  | .ops h k done todo :: K, .ok v, s =>
    bif passes E k v then
      match todo with
      | (k, c) :: todo => some (.run c true (.ops h k (v :: done) todo :: K) s)
      | [] => match h with
        | .ret => match done with | [] => pop K (.ret v) s | _ => none
        | .call f => calling E f (v :: done) K s fun v s => pop K (.ok v) s
        | h => apply E h (v :: done) s fun v s => pop K (.ok v) s
    else none
  | .seq b :: K, .ok _, s => some (.run b true K s)
  | .ite a b :: K, .ok v, s => branch E v a b K s
  | .fn args :: K, .ok v, s => called E v args K s fun v s => pop K (.ok v) s
  | .body _ _ :: K, .brk, s | .next _ _ :: K, .brk, s => pop K (.ok .unset) s
  | .body b n :: K, .ok _, s | .body b n :: K, .cont, s =>
    first ((fast E n).ev s fun _ s => some (.run b true (.body b n :: K) s)) fun _ => some (.run n false (.next b n :: K) s)
  | .next b n :: K, .ok _, s => some (.run b true (.body b n :: K) s)
  | .scope b :: K, r, s => pop K (r.closed b) ⟨s.nv, s.vars.map (·.outlive b) s.nv, shrunk s.heap b⟩
  | .back b old :: K, .ok _, s => pop K (.ok .unset) ⟨old.1, old.2, shrunk s.heap b⟩
  | .back b old :: K, .ret v, s => pop K (.ok (v.outlive b)) ⟨old.1, old.2, shrunk s.heap b⟩
  | .back .. :: _, _, _ => none
  | _ :: K, r, s => pop K r s

/-- A statement that is not tried in one step. -/
def large : Code → Bool
  | .loop .. | .scope .. | .brk | .cont | .ret _ | .alloca _ | .apart .. => true
  | .set _ a | .cast _ _ a | .span a | .load _ a | .probe _ a => large a
  | .bin _ _ a b | .step _ _ a b | .narrow a b | .store _ a b | .seq a b | .arg a b => large a || large b
  | .copy _ a b c | .fill a b c => large a || large b || large c
  | .ite a b c => large a || large b && large c
  | .call (.fn f) a => (match E.look f with | some (some (_, .once)) | some (some (_, .bytes)) => false | _ => true) || large a
  | .call .. => true
  | _ => false

abbrev Move := List Fr → S → Option Next

def apartOf : Code → Once Move
  | .ite c a b => ⟨fun K s => first ((fast E c).ev s fun v s => branch E v a b K s) fun _ => some (.run c false (.ite a b :: K) s)⟩
  | .call g args => ⟨fun K s => first ((fast E g).ev s fun v s => called E v args K s fun v s => pop E K (.ok v) s) fun _ => some (.run g false (.fn args :: K) s)⟩
  | c => match parts c with
    | some (h, k, a, r) => ⟨fun K s => some (.run a (!r.isEmpty) (.ops h k [] r :: K) s)⟩
    | none => ⟨fun K s => (fast E c).ev s fun v s => pop E K (.ok v) s⟩

def move : Code → Bool → Once Move
  | .seq a b, _ => bif large E a then ⟨fun K s => (move a false).run (.seq b :: K) s⟩ else
      ⟨fun K s => first ((fast E a).ev s fun _ s => (move b true).run K s) fun _ => some (.run a false (.seq b :: K) s)⟩
  | .loop b n, _ => ⟨fun K s => (move b true).run (.body b n :: K) s⟩
  | .brk, _ => ⟨fun K s => pop E K .brk s⟩
  | .cont, _ => ⟨fun K s => pop E K .cont s⟩
  | .set x e, false => ⟨fun K s => (move e false).run (.ops (.set x) .any [] [] :: K) s⟩
  | .ret e, _ => bif large E e then ⟨fun K s => (move e false).run (.ops .ret .any [] [] :: K) s⟩ else ⟨fun K s => first ((fast E e).ev s fun v s => pop E K (.ret v) s) fun _ => some (.run e false (.ops .ret .any [] [] :: K) s)⟩
  | .scope x n al body, _ => ⟨fun K s => (fast E n).ev s fun n s => match n with
      | .int n => born E n al s fun p t => setA x p t fun _ t => some (.run body true (.scope s.heap.top :: K) t)
      | _ => none⟩
  | .ite c a b, _ => ⟨fun K s => first ((fast E c).num s (fun n s => bif Nat.beq n 0 then (move b true).run K s else (move a true).run K s) fun v s => branch E v a b K s) fun _ => some (.run c false (.ite a b :: K) s)⟩
  | c, true => ⟨fun K s => first ((fast E c).ev s fun v s => pop E K (.ok v) s) fun _ => (apartOf E c).run K s⟩
  | c, false => apartOf E c

def step : G → Option G
  | .done => none
  | .run c try' K s ways => match (move E c try').run K s with
    | some (.run c try' K s) => some (.run c try' K s ways)
    | some (.fork a b K s) => some (.run a true K s ((b, K, s) :: ways))
    | some .last => match ways with | [] => some .done | (c, K, s) :: r => some (.run c true K s r)
    | none => none
end

/-! ## The first state, and the table of functions -/

def wordOf (n : Nat) : Val → Option Word
  | .int x => bif Nat.beq n 8 then some (.num x) else none
  | .unset => none
  | v => bif Nat.beq n 8 then some (.val v) else none
def asWord (o : Nat) : Init → Option Word | .val n v => bif Nat.beq (Nat.land o 7) 0 then wordOf n v else none | _ => none
def laid : Blk → Nat → List Init → Blk
  | B, _, [] => B
  | B, o, x :: r => match asWord o x with
    | some w => laid { B with t := B.t.set (Nat.shiftRight o 3) w 0 B.words } (Nat.add o 8) r
    | none => force (Nat.add o x.cells.length) fun e => laid (B.write o (x.cells.map .known)) e r
def extent (l : List Init) : Nat := l.foldr (fun x n => Nat.add x.cells.length n) 0
def constant (d : Nat × List Init) : Blk := laid ⟨extent d.2, false, d.1, .leaf .unset⟩ 0 d.2
def stacked : List Blk → Nat → Many Blk → Many Blk
  | [], _, t => t
  | B :: r, b, t => (setter b).run B t (stacked r (Nat.succ b))
def constants (P : Program) : Many Blk := stacked (P.data.map constant) 0 .nil
def heapOf (n : Nat) (t : Many Blk) (own : List Blk) : Heap := ⟨n + own.length, stacked own n t⟩

/-- .bytes of Check/Llvm -/
def fromBytes : Func :=
  let t : Ty := ⟨64, false, true⟩
  ⟨2, 4, .seq (.set 3 (.num 0)) (.seq (.seq (.set 2 (.num 0)) (.loop (.seq (.ite (.bin .lt t (.get 2) (.get 1)) .unset .brk)
    (.set 3 (.bin .or t (.get 3) (.bin .shl t (.load 1 (.step 1 t (.get 0) (.get 2))) (.bin .mul t (.get 2) (.num 8)))))) (.set 2 (.bin .add t (.get 2) (.num 1))))) (.ret (.get 3)))⟩
def hash (m : Nat) (s : String) : Nat := s.toByteArray.data.toList.foldr (fun c a => Nat.mod (Nat.add c.toNat (Nat.mul 257 a)) m) 0
def table (m : Nat) (marked : List String) : List (String × Func) → Trie (String × Func × How)
  | [] => .nil
  | e :: r => (table m marked r).set (hash m e.1) (e.1, e.2, bif marked.contains e.1 then .once else bif Nat.beq e.2.vars 3 && e.2 == showWords then .shows else bif Nat.beq e.2.vars 4 && e.2 == fromBytes then .bytes else .steps)
def lookIn (m : Nat) (t : Trie (String × Func × How)) (f : String) : Option (Option (Func × How)) :=
  match t.get (hash m f) with
  | some e => bif e.1 == f then some (some e.2) else none
  | none => some none
def names : Code → List String → List String
  | .fn f, l => f :: l
  | .set _ a, l | .cast _ _ a, l | .span a, l | .load _ a, l | .probe _ a, l | .ret a, l | .alloca a, l => names a l
  | .bin _ _ a b, l | .step _ _ a b, l | .narrow a b, l | .store _ a b, l | .seq a b, l | .arg a b, l | .call a b, l | .loop a b, l | .scope _ a _ b, l => names a (names b l)
  | .copy _ a b c, l | .fill a b c, l | .ite a b c, l => names a (names b (names c l))
  | _, l => l
/-- A modulus under which the names differ (a search). -/
def modulus (P : Program) : Nat :=
  let names := (P.funcs.foldl (fun l f => f.1 :: names f.2.body l) (P.data.flatMap (·.2.filterMap fun | .val _ (.fn f) => some f | _ => none))).mergeSort.eraseReps
  (((List.range 4000).map (4 * names.length + 1 + 7 * ·)).find? fun m => ((names.map (hash m)).mergeSort.eraseReps).length == names.length).getD 1

def begin (f : String) (args : List Val) (h : Heap) (E : Env) : Option G :=
  match calling E f (args.reverse.map .of) [] ⟨0, .nil, h⟩ fun _ _ => none with
  | some (.run c t K s) => some (.run c t K s [])
  | _ => none

end NistP.Small.Step
