/-!
# Sums of parts of masks (definitions)

A *part* of a mask `S` is a number whose ones lie inside `S`.  A relation between the operands of
an addition in a comb comes down to the question whether a number is a sum of one part of each of a few
masks.  The answer has a closed form, `payable`.  This file imports nothing; the theorems are in `CoinsThm`.
-/
namespace NistP

/-- `N` is the sum of one part of each mask. -/
def SumOfParts : List Nat → Nat → Prop
  | [], N => N = 0
  | S :: l, N => ∃ X M, X &&& S = X ∧ SumOfParts l M ∧ N = X + M

/-- The bit positions into which adding `a` and `b` carries. -/
def carries (a b : Nat) : Nat := (a + b) ^^^ a ^^^ b

/-- The bit positions into which adding up the list carries. -/
def carriesAll : List Nat → Nat
  | [] => 0
  | S :: l => carries S l.sum ||| carriesAll l

/-- `N` is at most `T`, and adding `N` and `T - N` carries into bit positions of `C` only. -/
def fitsPurse (T C N : Nat) : Bool :=
  Nat.ble N T && Nat.beq (carries N (T - N) &&& C) (carries N (T - N))

/-- The test for `SumOfParts`. -/
def payable (l : List Nat) (N : Nat) : Bool := fitsPurse l.sum (carriesAll l) N

end NistP
