import NistP.Inversion.MatrixDefs

/-!
# Sizes of the long numbers by pass (definitions)

The counter tells which of `f` and `g` may still be long: `f` if it is not negative, else `g`.  The other number is
short.  This file needs no library beyond Lean's core.
-/
namespace NistP.Inversion

/-- `f` if the counter is not negative, else `g`. -/
def State.long (s : State) : Int := if 0 ≤ s.y then s.f else s.g

/-- `g` if the counter is not negative, else `f`. -/
def State.short (s : State) : Int := if 0 ≤ s.y then s.g else s.f

/-- A table of sizes: inputs of `bits` bits, passes of `N` steps, and for each pass the bits of the long number,
of the short number, and of the entry in the short number's row and the second column of the matrix of all steps
so far (the short number's cofactor, if the cofactors start at 0 and 1 and are never divided). -/
structure Sizes where
  bits : Nat
  N : Nat
  long : List Nat
  short : List Nat
  co : List Nat

/-- The number of passes. -/
def Sizes.passes (S : Sizes) : Nat := S.long.length

/-- The table is true of the rule, for all odd `f` and `0 ≤ g ≤ f ≤ 2^bits`, and its passes suffice. -/
def Sizes.Holds (S : Sizes) (r : Rule) : Prop :=
  ∀ f g : Int, f % 2 = 1 → 0 ≤ g → g ≤ f → f ≤ 2 ^ S.bits →
    (∀ i < S.passes,
      let s := run r (start f g) (S.N * (i + 1))
      let T := mat r (start f g) (S.N * (i + 1))
      (s.long.natAbs < 2 ^ S.long.getD i 0 ∨ s.g = 0) ∧ s.short.natAbs < 2 ^ S.short.getD i 0 ∧
        (if 0 ≤ s.y then T.r else T.v).natAbs < 2 ^ S.co.getD i 0) ∧
    (Int.gcd f g = 1 → (run r (start f g) (S.N * S.passes)).f.natAbs = 1)

/-- The table that knows nothing of shrinking. -/
def Sizes.plain (bits N passes : Nat) : Sizes :=
  ⟨bits, N, .replicate passes bits, .replicate passes bits, (List.range passes).map fun i => N * (i + 1) + 1⟩

end NistP.Inversion
