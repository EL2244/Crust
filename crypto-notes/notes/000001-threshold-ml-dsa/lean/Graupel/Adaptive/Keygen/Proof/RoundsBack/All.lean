import Graupel.Adaptive.Keygen.Proof.RoundsBack.Carries
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Counts
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Guards
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Masks.Run
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Natives
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Parts
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Primes
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Retains
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Top
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Tosses
/-! # Part (b) on real messages: all steps -/
namespace Graupel.Adaptive.Keygen.RoundsBack
theorem claims_but (carries : Carries) : WayBack ∧ FromStandard := claims_from RoundsBack.parts RoundsBack.primes
  (natives_of Moulin.Engine.Reading.tails) tosses_le RoundsBack.counts RoundsBack.masks RoundsBack.guards carries RoundsBack.hosts
theorem claims : WayBack ∧ FromStandard := claims_but RoundsBack.carries
end Graupel.Adaptive.Keygen.RoundsBack
