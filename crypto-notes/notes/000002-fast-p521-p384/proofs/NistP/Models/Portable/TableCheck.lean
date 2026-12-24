import NistP.Models.Portable.Digits
import NistP.Spec.CombCheck

/-! # The portable comb tables, read from their words. This file does not import Mathlib. -/
namespace NistP.Models.Portable

/-- The number with these limbs of `r` bits, lowest first. -/
def limbsVal (r : Nat) : List Nat → Nat
  | [] => 0
  | a :: l => a + 2 ^ r * limbsVal r l

/-- Entry `i` of a table of words: `w` limbs of `x`, then `w` limbs of `y`. -/
def entryAt (r w : Nat) (l : List Nat) (i : Nat) : Nat × Nat :=
  (limbsVal r ((l.drop (2 * w * i)).take w), limbsVal r ((l.drop (2 * w * i + w)).take w))

def entries (r w : Nat) (l : List Nat) : List (Nat × Nat) := (List.range (l.length / (2 * w))).map (entryAt r w l)

/-- The eight lists of words hold the multiples of the base point that the comb looks up. -/
def tablesCheck (c : Params) (s : Shape) (r w : Nat) (ls : List (List Nat)) : Bool :=
  c.isCombs (c.gx, c.gy) s.schedule.tables (ls.map (entries r w))

end NistP.Models.Portable
