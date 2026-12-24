import NistP.Protocol.RareNumbers
import NistP.Models.Vartime.P384DoublesSeldom

/-!
# Honest inputs and P-384 in double-precision floating point

As `NistP.Protocol.RareIfma384`, for four and eight lanes.
-/
set_option exponentiation.threshold 600

namespace NistP.Vartime
open Curve Models.Vartime

/-- STATUS: P-384, four lanes of doubles, with the stored tables: the statements and numbers of `p384Ifma512_rare`. -/
theorem p384Avx2_rare : ∀ l ≥ 48, RareTwo p384Avx2Two l (1 / 2 ^ 370) ∧
    RareFour p384Avx2Four oddSetup (·.Fits 192) 16 l (1 / 2 ^ 330) (1 / 2 ^ 190) (1 / 2 ^ 158) := fun _ hl =>
  ⟨p384Avx2_seldom2.rareTwo avx2_isSum2 383 (by decide +kernel) (digest384 hl),
    NearRel'.rareFour (C := P384) p384Avx2_nearRel.prime one_ne_zero avx2_isSum4
      Finset.card_empty.le 16 92 2 383 (by decide +kernel) (digest384 hl)⟩

/-- STATUS: P-384, eight lanes of doubles, with the stored tables: the statements and numbers of `p384Ifma512_rare`. -/
theorem p384Avx512f_rare : ∀ l ≥ 48, RareTwo p384Avx512fTwo l (1 / 2 ^ 370) ∧
    RareFour p384Avx512fFour oddSetup (·.Fits 192) 16 l (1 / 2 ^ 330) (1 / 2 ^ 190) (1 / 2 ^ 158) := fun _ hl =>
  ⟨p384Avx512f_seldom2.rareTwo avx512f_isSum2 383 (by decide +kernel) (digest384 hl),
    NearRel'.rareFour (C := P384) p384Avx512f_nearRel.prime (inv_ne_zero P384.two_ne_zero_S) avx512f_isSum4
      Finset.card_empty.le 16 92 2 383 (by decide +kernel) (digest384 hl)⟩

end NistP.Vartime
