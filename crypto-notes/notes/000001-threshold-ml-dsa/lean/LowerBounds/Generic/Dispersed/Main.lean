import LowerBounds.Generic.Dispersed.Proof.Core
import LowerBounds.Generic.Dispersed.Proof.Counts
import LowerBounds.Generic.Dispersed.Proof.IsPrf
import LowerBounds.Generic.Dispersed.Proof.Ties
import LowerBounds.Generic.Dispersed.Proof.WindowsFigures
import LowerBounds.Generic.Dispersed.Proof.WindowsUnit
/-! # The claims on the dispersed signer

The witnesses and controls are in `Witness/`. -/
namespace LowerBounds.Generic.Dispersed.Main

theorem unforgeable : Unforgeable := Dispersed.unforgeable
theorem at_standard : Standard := atStandard
theorem disperses : Disperses := Dispersed.disperses
theorem opens : Opens := Dispersed.opens
theorem hidden : Hidden := Dispersed.hidden
theorem counts : Counts := Dispersed.counts
theorem divided : Divided := Dispersed.divided
theorem invertible : Invertible := Dispersed.invertible
theorem shifts : Shifts := Dispersed.shifts
theorem figures : Figures := Dispersed.figures
theorem signs : Signs := Dispersed.signs
theorem signs_valid : SignsValid := signsValid
theorem fails_refused : FailsRefused := failsRefused
theorem standard_fits : StandardFits := standardFits
theorem is_interface : IsInterface := isInterface
theorem to_raw : ToRaw := toRaw
theorem is_prf : IsPrf := isPrf
theorem signed_tests : SignedTests := signedTests

end LowerBounds.Generic.Dispersed.Main
