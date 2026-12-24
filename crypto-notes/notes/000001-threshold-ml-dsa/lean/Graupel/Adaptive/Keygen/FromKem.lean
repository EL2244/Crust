import Graupel.Adaptive.Keygen.RoundsUnderKeys
import Graupel.Adaptive.Keygen.Proof.Made.Couples
import Graupel.Adaptive.Keygen.Proof.Made.Faults
import Graupel.Adaptive.Keygen.Proof.Made.Guesses
import Graupel.Adaptive.Keygen.Proof.Made.Join
import Graupel.Adaptive.Keygen.Proof.Made.Renames
import Graupel.Adaptive.Keygen.Proof.Made.Runs
import Graupel.Adaptive.Keygen.Proof.Made.Sizes
/-! # Graupel with no dealer under adaptive corruption, all rounds on real messages with keys from a KEM: the theorems -/
namespace Graupel.Adaptive.Keygen.FromKem
theorem makes : Made.Makes := Made.makes_of Made.unmade_eq (Made.couples Made.renames) Made.faults Made.runs Made.guesses Made.tallies
theorem costs : Made.Costs := Made.costs
theorem unforgeable : Made.Holds Net.plain := Made.holds_of makes RoundsUnderKeys.unforgeable
theorem from_standard : Made.FromStandard := Made.fromStandard_of makes RoundsUnderKeys.from_standard
theorem figures : Made.Figures := Made.figures
theorem sized : Made.Sized := Made.sized
theorem sizes : Made.Sizes := Made.sizes
end Graupel.Adaptive.Keygen.FromKem
