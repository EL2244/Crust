import NistP.Scalar.Comb
import NistP.Spec.Params

/-!
# P-384 with 64-bit multiplications: the signs of the comb

This file does not import Mathlib, so that machine code can be proved against these definitions.
-/
namespace NistP.Models.P384Adx
open NistP.Sched

/-- The teeth of a table: the digits `first + spacing u + j`, `u ≤ low`, in column `j`; there are `low + 1`. -/
structure Teeth where
  first : Nat
  spacing : Nat
  low : Nat

/-- The four tables of 30,720 bytes in all, in the order in which a column adds them. -/
def small (e : Nat) : Teeth := [⟨202, 13, 6⟩, ⟨293, 13, 6⟩, ⟨98, 13, 7⟩, ⟨0, 14, 6⟩].getD e ⟨0, 0, 0⟩

/-- The four tables of 49,152 bytes. -/
def large (e : Nat) : Teeth := ⟨96 * e, 12, 7⟩

/-- The number whose bits are the signs of the 384 digits. -/
def signs (k : Nat) : Nat := ((makeOdd params384.n k).1 + 2 ^ 384) >>> 1

/-- Whether the result is negated. -/
def minus (k : Nat) : Bool := (makeOdd params384.n k).2

def Teeth.top (s : Teeth) (j : Nat) : Sel := .bit (s.first + s.spacing * s.low + j)

def Teeth.lows (s : Teeth) (j : Nat) : List Sel :=
  (List.range s.low).map fun u => .bit (s.first + s.spacing * u + j)

/-- The place in the table: bit `u` is set if tooth `u` has the sign of the top tooth. -/
def Teeth.place (s : Teeth) (k j : Nat) : Nat := index (signs k) ((s.top j).eval (signs k)) (s.lows j)

/-- Whether the entry is negated; `neg` is set for all columns but the highest. -/
def Teeth.flip (s : Teeth) (k j : Nat) (neg : Bool) : Bool := (!(s.top j).eval (signs k) ^^ minus k) ^^ neg

end NistP.Models.P384Adx
