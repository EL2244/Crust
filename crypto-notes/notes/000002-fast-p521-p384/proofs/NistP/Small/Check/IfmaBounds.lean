import NistP.Small.Check.IfmaSpans
import NistP.Small.Check.IfmaClasses
/-! # The bounds on the limbs with IFMA, which Words/Ifma states -/
namespace NistP.Small.X86.Ifma

def width521 (k : Nat) : Nat := 47 + (14 - k) / 11

/-- The most that the limbs hold in the classes below 200 (c/ifma.c): 0 for products, sums and tables, 100 for the first term of a sum. -/
def most (limbs c : Nat) : List Nat :=
  if limbs = 8 then .replicate 8 (if c = 0 then 9 * 2 ^ 45 else if c = 100 then 6 * 2 ^ 48 else 3 * 2 ^ 48 - 1)
  else (List.range 11).map fun k => if c = 0 then 2 ^ width521 k + 2 ^ 13 else if c = 100 then 2 ^ (width521 k + 4) else 2 ^ (width521 k + 1) - 2

/-- The least and the most of each limb. -/
def span (limbs c : Nat) : List (Nat × Nat) :=
  if c < 200 then (most limbs c).map (0, ·) else if c < 1000 then ((if limbs = 8 then spans384 else spans521).lookup c).getD []
  else (((if limbs = 8 then classes384 else classes521)[c - 1000]?).map (·.2)).getD []

/-- The weights of the words (none: those of the field) in the classes from 1000 on, which occur inside straight turns (Check/IfmaClasses) -/
def weights (limbs c : Nat) : List Int := (((if limbs = 8 then classes384 else classes521)[c - 1000]?).map (·.1)).getD []

def usual (limbs c : Nat) : Bool := c < 1000 || (weights limbs c).isEmpty

def le (limbs c d : Nat) : Bool := (usual limbs c && usual limbs d || c == d) &&
  (span limbs c).length == (span limbs d).length && ((span limbs c).zip (span limbs d)).all fun e => e.2.1 ≤ e.1.1 && e.1.2 ≤ e.2.2

end NistP.Small.X86.Ifma
