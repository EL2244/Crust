import Ml87.Glaze.Game.Signing.Main
/-! # Glaze at ML-DSA-87: how many blocks a signature takes -/
namespace Ml87.Glaze.Signing
open _root_.Glaze

theorem steers : Game.Steers := Game.Signing.Main.steers
theorem mostSteady : Game.MostSteady := Game.Signing.Main.mostSteady
theorem signRate : Game.SignRate := Game.Signing.Main.signRate
theorem signRateAbove : Game.SignRateAbove := Game.Signing.Main.signRateAbove
theorem blocksUnder : Game.BlocksUnder := Game.Signing.Main.blocksUnder
theorem blocks : Game.Blocks := Game.Signing.Main.blocks
theorem blocks₂ : Game.Blocks₂ := Game.Signing.Main.blocks₂
theorem blocks₃ : Game.Blocks₃ := Game.Signing.Main.blocks₃
theorem blockFigure : Game.BlockFigure := Game.Signing.Main.blockFigure
theorem normAndRange : Game.NormAndRange := Game.Signing.Main.normAndRange
theorem hintFigure : Game.HintFigure := Game.Signing.Main.hintFigure

end Ml87.Glaze.Signing
