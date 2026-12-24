import Spec.Basic

/-!
# Verus in Lean

The definitions over which `Gen/Verus.lean` prints the Verus specifications and contracts. Verus's
integers are `Int` and `Nat`, its machine integers are words with the operators of its bit-vector
mode, and a sequence is a list. A value that Verus leaves unspecified comes from `Unspecified`, and
the claims hold for every instance.
-/

namespace FrodoAsm.Verus

abbrev u8 := BitVec 8
abbrev u64 := BitVec 64
abbrev usize := BitVec 64
abbrev Seq (α : Type) := List α

/-- The values that Verus leaves unspecified. By vstd's lemmas an entry outside a sequence depends on
the length and the index alone, and below zero on the index alone. -/
class Unspecified where
  index : {α : Type} → [Inhabited α] → Nat → Int → α
  subrange : {α : Type} → Seq α → Int → Int → Seq α
  div_zero : Int → Int
  mod_zero : Int → Int
  asNat : Int → Nat
  asU : (w : Nat) → Int → BitVec w
  choose : (u8 → Bool) → u8
  choose_spec : ∀ (p : u8 → Bool) c, p c = true → p (choose p) = true

variable [U : Unspecified] {α : Type}

/-! ## Integers -/

/-- `x / y` and `x % y`, Euclidean as Lean's. By a positive literal they are printed as they are. -/
def div (x y : Int) : Int := if y = 0 then U.div_zero x else x / y
def mod (x y : Int) : Int := if y = 0 then U.mod_zero x else x % y

/-- `x as nat`. -/
def asNat (x : Int) : Nat := if 0 ≤ x then x.toNat else U.asNat x

/-- `x as u8` and `x as u64`. -/
def asU (w : Nat) (x : Int) : BitVec w :=
  if 0 ≤ x ∧ x < 2 ^ w then BitVec.ofNat w x.toNat else U.asU w x

/-- `choose|c: u8| p(c)`. -/
def choose (p : u8 → Prop) [DecidablePred p] : u8 := U.choose fun c => decide (p c)

/-! ## Sequences -/

def Seq.len (s : Seq α) : Nat := s.length

def Seq.new (len : Nat) (f : Int → α) : Seq α := (List.range len).map fun i : Nat => f i

def Seq.index [Inhabited α] (s : Seq α) (i : Int) : α :=
  if 0 ≤ i then s.getD i.toNat (U.index s.length i) else U.index 0 i

def Seq.subrange (s : Seq α) (i j : Int) : Seq α :=
  if 0 ≤ i ∧ i ≤ j ∧ j ≤ s.length then (s.take j.toNat).drop i.toNat else U.subrange s i j

def Seq.update (s : Seq α) (i : Int) (a : α) : Seq α := if 0 ≤ i then s.set i.toNat a else s

def Seq.add (s t : Seq α) : Seq α := s ++ t

/-! ## Contracts -/

/-- A reference to a slice or an array: its address and the number of its entries. -/
structure Slice where
  ptr : usize
  len : Nat

def u8.region (x : Slice) : usize × Nat := (x.ptr, x.len)
def u8.view (x : Slice) (mem : Memory) : Seq u8 := mem.bytes x.ptr x.len
def u64.region (x : Slice) : usize × Nat := (x.ptr, 8 * x.len)
def u64.view (x : Slice) (mem : Memory) : Seq u64 := memory_words x.ptr x.len mem

/-- The contract of a function at given arguments: the regions of its shared and of its mutable
references, and its clauses over the memory before and after a call. -/
structure Contract where
  reads : List (usize × Nat)
  writes : List (usize × Nat)
  requires : Memory → Prop
  ensures : Memory → Memory → Prop

/-! ## Recursion -/

theorem asNat_lt {x : Int} {n : Nat} (h0 : 0 ≤ x) (h : x < n) : asNat x < n := by
  rw [asNat, ite_eq_left h0]; omega

theorem Seq.len_subrange_lt (s : Seq α) {i : Int} (h0 : 0 < i) (h : i ≤ s.length) :
    Seq.len (Seq.subrange s i (Seq.len s)) < Seq.len s := by
  simp only [Seq.len] at *
  rw [Seq.subrange, ite_eq_left (by omega), List.length_drop, List.length_take]; omega

/-- Shows that the measure of a `decreases` clause falls at each recursive call. -/
macro "decreases" : tactic =>
  `(tactic| all_goals first
    | exact asNat_lt (by omega) (by omega)
    | exact Seq.len_subrange_lt _ (by omega) (by simp only [Seq.len] at *; omega))

end FrodoAsm.Verus
