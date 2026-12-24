import Graupel.Adaptive.Keygen.LatticeBack
import Graupel.Adaptive.Keygen.Messages
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Figures
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Join
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Widens
/-! # Part (b) on real messages: the claims from the steps that read real messages -/
namespace Graupel.Adaptive.Keygen.RoundsBack
theorem claims_from (parts : Parts) (primes : Primes) (natives : Natives) (tosses : Tosses) (counts : Counts) (masks : Masks) (guards : Guards)
    (carries : Carries) (hosts : Hosts) : WayBack ∧ FromStandard :=
  claims_of fun u f => wayBackWith_of parts primes (gathers_of natives tosses counts masks guards carries) widens hosts Messages.one_cell
    Moulin.Engine.Reading.kernels All.oneParty Back.reaches Back.rounds Back.tables (Back.long Back.ends) Back.tails Back.ends Back.eager
    Back.lowers Back.laws Back.mirrors Keygen.Whole.tailMatrix u f
end Graupel.Adaptive.Keygen.RoundsBack
