import Aggregate.Outer.Statement.Opening
/-! # Layout and bit slices of the outer proof

This module defines the layout of the outer proof's witness and the quantities derived from it, following sections 5
and 7 of specs/aggregate-proof-system.md. It also defines the map from logical to physical addresses, the Boolean
point of an integer, the bits of a word of `K`, and the claim on the bit slices of the witness that step 3 of the
outer verifier produces. A table `W` gives the word of `K` at each physical address, in the order that the commitment
uses. -/

open Finset

namespace Aggregate.Iop

/-- The eight layout words of a system of the outer proof, in the order of the key's prefix in section 6 of specs/aggregate-proof-system.md. The witness has
2^`mu` words, of which the last `cut` are zero and not committed, a bank holds
2^`lu` instances, and `nb` and `na` count the call banks and the AND banks. A matrix has 2^(`mi` + 5) rows, the
statement fills a block of 2^`sl` words with zeros after its end, and `nn` is the third word of the layout, which the
specification sets to 0 and this module does not read. -/
structure Layout where
  (mu lu nn nb na mi sl cut : ℕ)

namespace Layout
variable (ly : Layout)

/-- The number of committed words, 2^mu - cut, as in section 5 of specs/aggregate-proof-system.md. -/
def top : ℕ := 2 ^ ly.mu - ly.cut

/-- The number of row bits of a matrix, `mi + 5`. The five low bits cover the indices `xl` and `xg` of a row. -/
def m : ℕ := ly.mi + 5

/-- The number of bank coordinates, the ceiling of log2(nb + na). -/
def lf : ℕ := Nat.clog 2 (ly.nb + ly.na)

/-- The number of coordinates of a front row in section 7.1 of specs/aggregate-proof-system.md, `lu + 1 + lf`. These are
the instance bits, one bit for the half, and the bank bits. -/
def fv : ℕ := ly.lu + 1 + ly.lf

/-- The physical address of the logical address `y`. It reads `y` as column c = y mod 64 of instance n = floor(y / 64). It
splits n into u = n mod 2^lu and the bank b = floor(n / 2^lu), and returns u + 2^lu (c + 64 b). -/
def phys (y : ℕ) : ℕ := y / 64 % 2 ^ ly.lu + 2 ^ ly.lu * (y % 64 + 64 * (y / 64 / 2 ^ ly.lu))

end Layout

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E]

/-- The Boolean point whose coordinate `b` is 1 if bit `b` of `y` is set, and 0 otherwise. -/
def bitsOf (y : ℕ) : ℕ → E := fun b => if y.testBit b then 1 else 0

/-- Bit `z` of the word `w`, taken as coordinate `z` of `w` in the basis `β` of K over the field of two elements. The
intended basis `β` is the words X^z, so this is the coefficient of X^z in `w`. -/
noncomputable def bit (β : Module.Basis (Fin 64) (ZMod 2) K) (w : K) (z : Fin 64) : ZMod 2 :=
  β.repr w z

/-- The claims `s` on the bit slices of `W` at the point `rp` are true. For each `z`, `s z` equals the sum over physical
addresses y below 2^mu of the weight `eqv mu rp y` times bit `z` of `W y`, read as 0 or 1. These are the 64 claims
that step 3 of the outer verifier yields, with `rp` in physical order. -/
def Slices (β : Module.Basis (Fin 64) (ZMod 2) K) (mu : ℕ) (W : ℕ → K) (rp : ℕ → E)
    (s : Fin 64 → E) : Prop :=
  ∀ z, s z = ∑ y ∈ range (2 ^ mu), eqv mu rp y * if bit β (W y) z = 1 then 1 else 0

end Aggregate.Iop
