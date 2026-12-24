import NistP.Protocol.RareNumbers
import NistP.Protocol.UndecidedLanes521

/-!
# Honest inputs and P-521 in double-precision floating point

The models that recode by themselves, with odd numbers for the caller's points. The model for four lanes refuses a scalar of `G` within `2^260` of
zero, which sets its numbers.
-/
set_option exponentiation.threshold 600

namespace NistP.Vartime
open Curve Models.Vartime

/-- STATUS: P-521, four lanes of doubles, with the stored tables. For independent uniform scalars, points, keys, nonces and
digests of at least 64 bytes the models need the complete sum with probability at most: `2^-500` for `mul2` and
`ecdsaVerify`; `2^-247` with a prepared point, and for `schnorrCheck` with a challenge fixed beforehand whose proposal is right,
has at most 261 bits and is in lowest terms with a number from `2^16` on (`2^-217` if its numbers are only not both even). The chance is at most
`2^-245` that the proposal is such and verification with a guess of an even `y`, for a signer who makes the y-coordinate even, still needs it.

Remark: the bounds with a proposal hold given such a proposal. No code is tied to these models here. -/
theorem p521Avx2_rare : ∀ l ≥ 64, RareTwo p521Avx2Two l (1 / 2 ^ 500) ∧
    RareFour p521Avx2Four oddSetup (·.Fits 261) 16 l (1 / 2 ^ 247) (1 / 2 ^ 245) (1 / 2 ^ 217) := fun _ hl =>
  ⟨p521Avx2_seldom2.rareTwo p521Avx2_isSum2 512 (by decide +kernel) (digest521 hl),
    NearRel'.rareFour (C := P521) p521Avx2_nearRel one_ne_zero p521Avx2_isSum4
      (nearZero_card P521 (2 ^ 260)) 16 125 2 512 (by decide +kernel) (digest521 hl)⟩

open P521Avx512f in
/-- STATUS: P-521, eight lanes of doubles, with the stored steps and the stored table. For independent uniform scalars, points, keys,
nonces and digests of at least 64 bytes the models need
the complete sum with probability at most: `2^-460` with a prepared point, and for `schnorrCheck` with a challenge fixed
beforehand whose proposal is right, has at most 263 bits and is in lowest terms with a number from `2^16` on (`2^-229` if its
numbers are only not both even). The chance is at most `2^-257` that the proposal is such and verification with a guess of an even `y`, for a
signer who makes the y-coordinate even, still needs it.

Remark: the bounds with a proposal hold given such a proposal. No code is tied to these models here. -/
theorem p521Avx512f_rare : ∀ l ≥ 64, RareFour (p521Avx512fFour (entryOf stored)) oddSetup (·.Fits 263) 16 l
    (1 / 2 ^ 460) (1 / 2 ^ 257) (1 / 2 ^ 229) := fun _ hl =>
  NearRel'.rareFour (C := P521) (p521Avx512f_nearRel table_ok).prime one_ne_zero (p521Avx512f_isSum4 table_ok)
    Finset.card_empty.le 16 128 3 512 (by decide +kernel) (digest521 hl)

end NistP.Vartime
