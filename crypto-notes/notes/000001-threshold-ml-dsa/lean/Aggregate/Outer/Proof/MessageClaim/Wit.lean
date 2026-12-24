import Aggregate.Outer.Statement.Rounds
/-! # A field for witnesses on the fold of claims

This module defines the field `E4` for witnesses on the fold of section 8 of specs/aggregate-proof-system.md and counts its elements. -/

open Finset

namespace Aggregate.Iop.MessageClaim

/-- The finite field of 2^256 elements, taken as `GaloisField 2 256`. It stands for the field E_4 of section 1 of specs/aggregate-proof-system.md, over which
the fold of claims runs. It fixes no representation by limbs. -/
abbrev E4 : Type := GaloisField 2 256

noncomputable instance : Fintype E4 := Fintype.ofFinite _

theorem card_E4 : Fintype.card E4 = 2 ^ 256 := by
  rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 256 (by norm_num)

end Aggregate.Iop.MessageClaim
