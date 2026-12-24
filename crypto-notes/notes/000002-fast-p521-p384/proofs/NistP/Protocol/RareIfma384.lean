import NistP.Protocol.RareNumbers
import NistP.Models.Vartime.P384IfmaSeldom

/-!
# Honest inputs and P-384 in IFMA

The models that recode by themselves, with odd numbers for the caller's points. Proposals for the short pair may have 192
bits, as those of Euclid's algorithm have. The reduction of the method sometimes gives 193, or stalls (`NistP.Protocol.UndecidedHalf`).
-/
set_option exponentiation.threshold 600

namespace NistP.Vartime
open Curve Models.Vartime

/-- STATUS: P-384, eight IFMA lanes, with the stored tables. For independent uniform scalars, points, keys, nonces
and digests of at least 48 bytes the models need the complete sum with probability at most: `2^-370` for `mul2` and
`ecdsaVerify`; `2^-330` with a prepared point, and for `schnorrCheck` with a challenge fixed beforehand whose proposal is right,
has at most 192 bits and is in lowest terms with a number from `2^16` on (`2^-158` if its numbers are only not both even). The chance is at most
`2^-190` that the proposal is such and verification with a guess of an even `y`, for a signer who makes the y-coordinate even, still needs it.

Remark: the bounds with a proposal hold given such a proposal. No code is tied to these models here. -/
theorem p384Ifma512_rare : ∀ l ≥ 48, RareTwo p384Ifma512Two l (1 / 2 ^ 370) ∧
    RareFour p384Ifma512Four oddSetup (·.Fits 192) 16 l (1 / 2 ^ 330) (1 / 2 ^ 190) (1 / 2 ^ 158) := fun _ hl =>
  ⟨p384Ifma512_seldom2.rareTwo P384Ifma512.isSum2 383 (by decide +kernel) (digest384 hl),
    NearRel'.rareFour (C := P384) p384Ifma512_nearRel.prime one_ne_zero P384Ifma512.isSum4
      Finset.card_empty.le 16 92 2 383 (by decide +kernel) (digest384 hl)⟩

open P384Ifma256 in
private theorem ifma256 : IsSum2 p384Ifma256Two ∧ IsSum4 192 p384Ifma256Four := by
  refine ⟨ifma256_isSum2 (tab := fun P => planeEntry (mul2Tables P)) fun P hP j hj i hi => ?_,
    ifma256_isSum4 (tab := fun P Q => planeEntry (halfTables P Q)) fun P hP Q hQ j hj i hi => ?_⟩
  · have en : ∀ j < 4, ∀ i < 8, (tableOf (partTeeth j 0).1 (partTeeth j 0).2).entry i =
        ((2 * i + 1 : ℕ) : ℤ) * 2 ^ (96 * j) := by decide +kernel
    rw [en j hj i hi]
    exact planeTables_ok (P := fun _ => P) (fun _ _ => isAff_coords hP) _ rfl j hj i hi
  · have en : ∀ j < 4, ∀ i < 8, (tableOf (halfTeeth (j % 2) 0).1 (halfTeeth (j % 2) 0).2).entry i =
        ((2 * i + 1 : ℕ) : ℤ) * 2 ^ (4 * (j % 2)) := by decide +kernel
    rw [en j hj i hi]
    refine planeTables_ok (P := fun j => both P Q (j / 2)) (fun j hj => ?_)
      (p := fun j => both (coords P) (coords Q) (j / 2)) (fun j => 4 * (j % 2)) rfl j hj i hi
    interval_cases j
    exacts [isAff_coords hP, isAff_coords hP, isAff_coords hQ, isAff_coords hQ]

/-- STATUS: P-384, four IFMA lanes, with the making of its tables and the stored tables: the statements and numbers
of `p384Ifma512_rare`. -/
theorem p384Ifma256_rare : ∀ l ≥ 48, RareTwo p384Ifma256Two l (1 / 2 ^ 370) ∧
    RareFour p384Ifma256Four oddSetup (·.Fits 192) 16 l (1 / 2 ^ 330) (1 / 2 ^ 190) (1 / 2 ^ 158) := fun _ hl =>
  ⟨p384Ifma256_seldom2.rareTwo ifma256.1 383 (by decide +kernel) (digest384 hl),
    NearRel'.rareFour (C := P384) p384Ifma256_nearRel.prime one_ne_zero ifma256.2
      Finset.card_empty.le 16 92 2 383 (by decide +kernel) (digest384 hl)⟩

/-- STATUS: P-384, two IFMA lanes, with the stored tables: the statements and numbers of `p384Ifma512_rare` on prepared
points, `schnorrCheck` and verification with a guess of an even `y`. -/
theorem p384Ifma128_rareFour : ∀ l ≥ 48,
    RareFour p384Ifma128Four oddSetup (·.Fits 192) 16 l (1 / 2 ^ 330) (1 / 2 ^ 190) (1 / 2 ^ 158) := fun _ hl =>
  NearRel'.rareFour (C := P384) p384Ifma128_nearRel one_ne_zero P384Ifma128.isSum4
    Finset.card_empty.le 16 94 3 383 (by decide +kernel) (digest384 hl)

end NistP.Vartime
