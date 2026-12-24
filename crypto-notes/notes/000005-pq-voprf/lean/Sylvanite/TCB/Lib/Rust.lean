/-!
What Rust's integer, slice and vector operations do, written from the Rust Reference (operator expressions, type
casts, array and index expressions) and the documentation of core and alloc. Nothing here mentions Aeneas.
An integer is an `Int` in the range of its type, a slice, array or vector is a `List`, and an operation that can
panic returns `none` when it does. Arithmetic is that of builds with overflow checks; builds without them differ
only where these panic, which makes no difference to code that is proved not to panic.

Not modelled: limits on memory and the stack, and Drop.
Operations that clone are described for a `clone` that returns its argument.
-/
namespace Rust

/-! ## Integers -/

/-- An integer type. usize and isize have 32 or 64 bits on the targets considered. -/
structure Ty where
  bits : Nat
  signed : Bool

namespace Ty
variable (t : Ty)
def min : Int := if t.signed then -2 ^ (t.bits - 1) else 0
def max : Int := if t.signed then 2 ^ (t.bits - 1) - 1 else 2 ^ t.bits - 1
def fits (x : Int) : Bool := t.min ≤ x && x ≤ t.max
/-- The value of the type that equals x modulo 2^bits: `as` between integers, wrapping add, sub and mul. -/
def wrap (x : Int) : Int := t.min + (x - t.min) % 2 ^ t.bits
/-- x, or a panic (`None` for checked add, sub, mul, div; `Err` for try_from) if it is out of range. -/
def checked (x : Int) : Option Int := if t.fits x then some x else none
/-- The nearest value of the type: saturating add and sub. -/
def clamp (x : Int) : Int := if x < t.min then t.min else if t.max < x then t.max else x
/-- The wrapped value, and whether it differs from x: overflowing add, sub and mul. -/
def overflowing (x : Int) : Int × Bool := (t.wrap x, !t.fits x)

def add (a b : Int) := t.checked (a + b)
def sub (a b : Int) := t.checked (a - b)
def mul (a b : Int) := t.checked (a * b)
def neg (a : Int) := t.checked (-a)
/-- Rounds towards zero. Panics on zero and on MIN / -1. -/
def div (a b : Int) : Option Int := if b = 0 then none else t.checked (a.tdiv b)
/-- Has the sign of a. Panics when the division does. -/
def rem (a b : Int) : Option Int := (t.div a b).map fun q => a - q * b
/-- Panics unless 0 ≤ s < bits. Bits shifted out are lost. -/
def shl (a s : Int) : Option Int := if 0 ≤ s ∧ s < t.bits then some (t.wrap (a * 2 ^ s.toNat)) else none
/-- Logical on unsigned types, arithmetic on signed ones: both round down. -/
def shr (a s : Int) : Option Int := if 0 ≤ s ∧ s < t.bits then some (a / 2 ^ s.toNat) else none
end Ty

/-- Bit i of x in two's complement (`/` rounds down). -/
def bit (x : Int) (i : Nat) : Bool := x / 2 ^ i % 2 = 1

/-- The bits of r are given by f. Only one value of the type has them (`Lib.bits_unique`). -/
def Ty.HasBits (t : Ty) (r : Int) (f : Nat → Bool) : Prop := ∀ i < t.bits, bit r i = f i
/-- r = x op y for &, | and ^, given the operation on bits. -/
def Ty.Bitwise (t : Ty) (op : Bool → Bool → Bool) (x y r : Int) : Prop := t.HasBits r fun i => op (bit x i) (bit y i)
/-- r = x.rotate_right(s): bit i of r is bit (i + s) mod bits of x. Then x = r.rotate_left(s). -/
def Ty.RotatedRight (t : Ty) (x : Int) (s : Nat) (r : Int) : Prop := t.HasBits r fun i => bit x ((i + s) % t.bits)

/-- The number of zero bits above the highest one. -/
def Ty.leadingZeros (t : Ty) (x : Int) : Nat := ((List.range t.bits).reverse.takeWhile fun i => !bit x i).length

/-- The bytes of x, least significant first. -/
def Ty.leBytes (t : Ty) (x : Int) : List Int := (List.range (t.bits / 8)).map fun i => x / 256 ^ i % 256
/-- The value with these bytes, least significant first. -/
def Ty.ofLeBytes (t : Ty) (l : List Int) : Int := t.wrap (l.foldr (fun b r => b + 256 * r) 0)

/-! ## Slices, arrays and vectors -/

variable {α : Type}

/-- s[i] -/
def index (s : List α) (i : Nat) : Option α := s[i]?
/-- s[i] = x -/
def update (s : List α) (i : Nat) (x : α) : Option (List α) := if i < s.length then some (s.set i x) else none
/-- s[i..j]; also s.get(i..j), where `none` is `None`. s[..j] has i = 0 and s[i..] has j = s.len(). -/
def range (s : List α) (i j : Nat) : Option (List α) :=
  if i ≤ j ∧ j ≤ s.length then some ((s.take j).drop i) else none
/-- s after the part that starts at i has been overwritten with p. -/
def splice (s : List α) (i : Nat) (p : List α) : List α := s.take i ++ p ++ s.drop (i + p.length)
def splitAt (s : List α) (i : Nat) : Option (List α × List α) :=
  if i ≤ s.length then some (s.take i, s.drop i) else none
def swap (s : List α) (i j : Nat) : Option (List α) := do
  let x ← s[i]?
  let y ← s[j]?
  pure ((s.set i y).set j x)
def fill (s : List α) (x : α) : List α := List.replicate s.length x
/-- Panics unless the lengths are equal. -/
def copyFrom (s src : List α) : Option (List α) := if s.length = src.length then some src else none
/-- push (one element) and extend_from_slice. -/
def append (limit : Nat) (v s : List α) : Option (List α) :=
  if v.length + s.length ≤ limit then some (v ++ s) else none
def resize (v : List α) (n : Nat) (x : α) : List α := v.take n ++ List.replicate (n - v.length) x

/-- == on slices, arrays and vectors, given == on the elements. -/
def eqBy {β : Type} (eq : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x :: s, y :: t => eq x y && eqBy eq s t
  | _, _ => false
def splitFirst : List α → Option (α × List α)
  | [] => none
  | x :: s => some (x, s)

/-- A mutable borrow: the value lent, and the owner's value once the borrower leaves a new one. -/
abbrev Borrow (β γ : Type) := β × (β → γ)
/-- &mut s[i] -/
def indexMut (s : List α) (i : Nat) : Option (Borrow α (List α)) := (index s i).map fun x => (x, s.set i)
/-- &mut s[i..j] -/
def rangeMut (s : List α) (i j : Nat) : Option (Borrow (List α) (List α)) := (range s i j).map fun p => (p, splice s i)
def splitAtMut (s : List α) (i : Nat) : Option (Borrow (List α × List α) (List α)) :=
  (splitAt s i).map fun p => (p, fun q => q.1 ++ q.2)

end Rust
