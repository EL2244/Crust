import Lean
/-!
# Strings, characters, arrays, tables and ranges that a kernel can run

Lean's own depend on operations that a kernel runs slowly or not at all. `copy.py` copies the C parser into this
namespace, where these names denote the definitions below.
-/
namespace NistP.Read
variable {α β : Type} {m : Type → Type}

structure Char where
  toNat : Nat
  deriving DecidableEq, Inhabited

/-- The characters as digits to the base 256, the first one highest, behind a digit 1; and their number. -/
structure String where
  length : Nat
  code : Nat
  deriving DecidableEq

scoped instance : BEq Nat := ⟨Nat.beq⟩
instance : BEq Char := ⟨fun a b => Nat.beq a.toNat b.toNat⟩
instance : BEq String := ⟨fun a b => Nat.beq a.code b.code⟩
def String.empty : String := ⟨0, 1⟩
instance : Inhabited String := ⟨.empty⟩
instance : LE Char := ⟨fun a b => Nat.ble a.toNat b.toNat = true⟩
instance (a b : Char) : Decidable (a ≤ b) := inferInstanceAs (Decidable (_ = true))

namespace Char
def ofNat (n : Nat) : Char := ⟨n⟩
def within (c : Char) (a b : Nat) : Bool := Nat.ble a c.toNat && Nat.ble c.toNat b
def isDigit (c : Char) : Bool := c.within 48 57
def isLower (c : Char) : Bool := c.within 97 122
def isAlphanum (c : Char) : Bool := c.isLower || c.within 65 90 || c.isDigit
def toLower (c : Char) : Char := bif c.within 65 90 then ⟨c.toNat + 32⟩ else c
end Char

namespace String
def push (s : String) (c : Char) : String := ⟨s.length + 1, s.code * 256 + c.toNat⟩
def append (a b : String) : String := ⟨a.length + b.length, (a.code - 1) <<< (8 * b.length) + b.code⟩
instance : Append String := ⟨append⟩
def join (l : List String) : String := l.foldl append empty
def ofList (l : List Char) : String := l.foldl push empty
/-- The last `k` digits of `n`, before `l`. -/
def digits : Nat → Nat → List Char → List Char
  | 0, _, l => l
  | k + 1, n, l => digits k (n / 256) (⟨n % 256⟩ :: l)
def toList (s : String) : List Char := digits s.length s.code []
def dropEnd (s : String) (n : Nat) : String := bif Nat.ble n s.length then ⟨s.length - n, s.code >>> (8 * n)⟩ else empty
def drop (s : String) (n : Nat) : String := ⟨s.length - n, s.code % 256 ^ (s.length - n) + 256 ^ (s.length - n)⟩
def startsWith (s p : String) : Bool := Nat.ble p.length s.length && s.dropEnd (s.length - p.length) == p
def endsWith (s p : String) : Bool := Nat.ble p.length s.length && s.drop (s.length - p.length) == p
def toString (s : String) : String := s
def contains (s : String) (c : Char) : Bool := s.toList.contains c
def front (s : String) : Char := s.toList.headD ⟨65⟩
/-- `skip` characters belong to a separator that was found. -/
def pieces (p : List Char) : List Char → Nat → List Char → List String
  | [], _, w => [ofList w.reverse]
  | _ :: r, skip + 1, w => pieces p r skip w
  | c :: r, 0, w => bif p.isPrefixOf (c :: r) then ofList w.reverse :: pieces p r (p.length - 1) [] else pieces p r 0 (c :: w)
def splitOn (s p : String) : List String := pieces p.toList s.toList 0 []
def before : List Char → List Char → Bool
  | a :: l, b :: r => bif a == b then before l r else a ≤ b
  | l, _ => l.isEmpty
def sorted (l : List String) : List String :=
  l.foldr (fun a r => r.takeWhile (fun b => before b.toList a.toList) ++ a :: r.dropWhile fun b => before b.toList a.toList) []
end String

class Show (α : Type) where
  toString : α → String
/-- The last `k` decimal digits of `n` at most, before `l`; `n` has at most `n + 1`. -/
def decimal : Nat → Nat → List Char → List Char
  | 0, _, l => l
  | k + 1, n, l => bif Nat.blt n 10 then ⟨48 + n⟩ :: l else decimal k (n / 10) (⟨48 + n % 10⟩ :: l)
def digitsOf (n : Nat) : String := .ofList (decimal (n + 1) n [])
instance : Show String := ⟨id⟩
instance : Show Char := ⟨String.push .empty⟩
instance : Show Nat := ⟨digitsOf⟩

/-- Entry 0, those at odd places, those at even places. -/
inductive Tree (α : Type) where
  | leaf | node (x : α) (odd even : Tree α)

namespace Tree
def get? : Tree α → Nat → Option α
  | leaf, _ => none
  | node x l r, i => bif i == 0 then some x else bif i % 2 == 1 then l.get? (i / 2) else r.get? (i / 2 - 1)
/-- At a place that is taken, or at the first free one. -/
def set : Tree α → Nat → α → Tree α
  | leaf, _, y => node y leaf leaf
  | node x l r, i, y => bif i == 0 then node y l r else bif i % 2 == 1 then node x (l.set (i / 2) y) r else node x l (r.set (i / 2 - 1) y)
def weave : List α → List α → List α
  | x :: l, y :: r => x :: y :: weave l r
  | l, _ => l
def toList : Tree α → List α
  | leaf => []
  | node x l r => x :: weave l.toList r.toList
end Tree

def each [Monad m] (f : α → β → m (ForInStep β)) : List α → β → m β
  | [], b => pure b
  | a :: l, b => do match ← f a b with
    | .done b => pure b
    | .yield b => each f l b
scoped instance [Monad m] : ForIn m (List α) α := ⟨fun l b f => each f l b⟩

structure Array (α : Type) where
  size : Nat := 0
  tree : Tree α := .leaf

namespace Array
instance : Inhabited (Array α) := ⟨{}⟩
def push (a : Array α) (x : α) : Array α := ⟨a.size + 1, a.tree.set a.size x⟩
def toList (a : Array α) : List α := a.tree.toList
def more (a : Array α) (l : List α) : Array α := l.foldl push a
instance : GetElem? (Array α) Nat α fun _ _ => False where
  getElem _ _ h := h.elim
  getElem? a i := a.tree.get? i
  getElem! a i := (a.tree.get? i).getD default
instance : Append (Array α) := ⟨fun a b => a.more b.toList⟩
instance : HAppend (Array α) (List α) (Array α) := ⟨more⟩
instance [Monad m] : ForIn m (Array α) α := ⟨fun a => forIn a.toList⟩
def getD (a : Array α) (i : Nat) (x : α) : α := (a.tree.get? i).getD x
def isEmpty (a : Array α) : Bool := a.size == 0
def extract (a : Array α) (i j : Nat) : Array α := more {} ((List.range' i (j - i)).filterMap a.tree.get?)
def any (a : Array α) (p : α → Bool) : Bool := a.toList.any p
def flatten (a : Array (Array α)) : Array α := a.toList.foldl (· ++ ·) {}
end Array
def arrayOf (l : List α) : Array α := Array.more {} l

/-- A text: 256 characters to an entry of `full`, the first one lowest, and those that are left in `rest`. -/
structure Text where
  size : Nat := 0
  full : Array Nat := {}
  rest : Nat := 0
def Text.push (t : Text) (c : Nat) : Text :=
  let x := t.rest + c <<< (8 * (t.size % 256))
  bif t.size % 256 == 255 then ⟨t.size + 1, t.full.push x, 0⟩ else ⟨t.size + 1, t.full, x⟩
/-- Zero behind the end. -/
def Text.at (t : Text) (i : Nat) : Nat := (t.full.getD (i / 256) t.rest >>> (8 * (i % 256))) % 256 * (Nat.blt i t.size).toNat
instance : GetElem? Text Nat Nat fun _ _ => False where
  getElem _ _ h := h.elim
  getElem? t i := some (t.at i)
  getElem! t i := t.at i

/-- A search tree; the binary digits of the key's code choose the way down. -/
structure Std.HashMap (κ β : Type) where
  tree : Tree (κ × Option β)

namespace Std.HashMap
def find (k : String) : Tree (String × Option β) → Nat → Option β
  | .leaf, _ => none
  | .node x l r, i => bif x.1 == k then x.2 else bif i % 2 == 1 then find k l (i / 2) else find k r (i / 2)
def put (k : String) (v : Option β) : Tree (String × Option β) → Nat → Tree (String × Option β)
  | .leaf, _ => .node (k, v) .leaf .leaf
  | .node x l r, i => bif x.1 == k then .node (k, v) l r else bif i % 2 == 1 then .node x (put k v l (i / 2)) r else .node x l (put k v r (i / 2))
def place (k : String) : Nat := k.code % 1000000007
instance : EmptyCollection (HashMap String β) := ⟨⟨.leaf⟩⟩
instance : GetElem? (HashMap String β) String β fun _ _ => False where
  getElem _ _ h := h.elim
  getElem? t k := find k t.tree (place k)
def contains (t : HashMap String β) (k : String) : Bool := t[k]?.isSome
def getD (t : HashMap String β) (k : String) (v : β) : β := t[k]?.getD v
def insert (t : HashMap String β) (k : String) (v : β) : HashMap String β := ⟨put k (some v) t.tree (place k)⟩
def erase (t : HashMap String β) (k : String) : HashMap String β := ⟨put k none t.tree (place k)⟩
end Std.HashMap

structure Range where
  start : Nat
  stop : Nat
/-- `k` turns from `i` on. -/
def Range.loop [Monad m] (f : Nat → β → m (ForInStep β)) : Nat → Nat → β → m β
  | 0, _, b => pure b
  | k + 1, i, b => do match ← f i b with
    | .done b => pure b
    | .yield b => loop f k (i + 1) b
instance [Monad m] : ForIn m Range Nat := ⟨fun r b f => Range.loop f (r.stop - r.start) r.start b⟩

/-- The same, with `stop` where the turns are used up. -/
def Range.capped [Monad m] (stop : m β) (f : Nat → β → m (ForInStep β)) : Nat → Nat → β → m β
  | 0, _, _ => stop
  | k + 1, i, b => do match ← f i b with
    | .done b => pure b
    | .yield b => capped stop f k (i + 1) b

/-- Characters above 255 count as 255. -/
def codes (s : _root_.String) : List Nat := s.toList.map fun c => min 255 c.toNat
def String.of (s : _root_.String) : String := .ofList ((codes s).map Char.mk)
def String.out (s : String) : _root_.String := .ofList (s.toList.map fun c => .ofNat c.toNat)
/-- The pieces one after the other. -/
def Text.of (l : List _root_.String) : Text := l.foldl (fun t s => (codes s).foldl Text.push t) {}

open Lean
scoped macro_rules
  | `(#[$l,*]) => `(arrayOf [$l,*])
  | `([$a : $b]) => `(Range.mk $a $b)
  | `(s! $s:interpolatedStr) => do s.expandInterpolatedStr (← `(String)) (← `(Show.toString)) (← `(Show.toString))
@[scoped macro char] def chars : Macro := fun s => `(Char.mk $(quote (s.isCharLit?.getD default).toNat))
@[scoped macro str] def strings : Macro := fun s => let x := String.of (s.isStrLit?.getD default); `(String.mk $(quote x.length) $(quote x.code))

end NistP.Read
