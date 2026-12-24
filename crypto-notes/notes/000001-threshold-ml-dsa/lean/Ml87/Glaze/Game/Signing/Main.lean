import Ml87.Glaze.Game.Proof.Signing.Above
import Ml87.Glaze.Game.Proof.Signing.Split
import Ml87.Glaze.Game.Proof.Signing.Pins
import Ml87.Glaze.Game.Proof.Signing.Thin
import Ml87.Glaze.Game.Proof.Signing.Long
import Ml87.Glaze.Game.Proof.Signing.Range
-- A copy of `Glaze.Game.Signing.Main` at the constants of ML-DSA-87.
/-! # Glaze: how many blocks a signature takes -/
namespace Glaze.Game.Signing.Main

theorem steers : Steers := steers_of freshens
theorem mostSteady : MostSteady := mostSteady_of thinMostly thinPins
theorem signRate : SignRate := signRate_of (accepts_of split) releases freshens
theorem signRateAbove : SignRateAbove := signRateAbove_of split freshens
theorem blocksUnder : BlocksUnder := blocksUnder_of (accepts_of split) releases
theorem blocks : Blocks := blocks_of (accepts_of split) releases mostSteady
theorem blocks₂ : Blocks₂ := blocks₂_of (accepts_of split) releases mostSteady
theorem blocks₃ : Blocks₃ := blocks₃_of (accepts_of split) releases mostSteady
theorem blockFigure : BlockFigure := Signing.blockFigure
theorem normAndRange : NormAndRange := normAndRange_of shortMostly longSmall rangeRare
theorem hintFigure : HintFigure := hintFigure_of normAndRange

end Glaze.Game.Signing.Main
