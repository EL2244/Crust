import Glaze.Finer.Game.Signing.Main
/-! # Glaze at ML-DSA-65: how many blocks a signature takes -/
namespace Glaze.Finer.Signing
open _root_.Glaze

theorem steers : _root_.Glaze.Game.Steers := _root_.Glaze.Game.Signing.Main.steers
theorem mostSteady : _root_.Glaze.Game.MostSteady := _root_.Glaze.Game.Signing.Main.mostSteady
theorem signRate : _root_.Glaze.Game.SignRate := _root_.Glaze.Game.Signing.Main.signRate
theorem signRateAbove : _root_.Glaze.Game.SignRateAbove := _root_.Glaze.Game.Signing.Main.signRateAbove
theorem blocksUnder : _root_.Glaze.Game.BlocksUnder := _root_.Glaze.Game.Signing.Main.blocksUnder
theorem blocks : _root_.Glaze.Game.Blocks := _root_.Glaze.Game.Signing.Main.blocks
theorem blocks₂ : _root_.Glaze.Game.Blocks₂ := _root_.Glaze.Game.Signing.Main.blocks₂
theorem blocks₃ : _root_.Glaze.Game.Blocks₃ := _root_.Glaze.Game.Signing.Main.blocks₃
theorem blockFigure : _root_.Glaze.Game.BlockFigure := _root_.Glaze.Game.Signing.Main.blockFigure
theorem normAndRange : _root_.Glaze.Game.NormAndRange := _root_.Glaze.Game.Signing.Main.normAndRange
theorem hintFigure : _root_.Glaze.Game.HintFigure := _root_.Glaze.Game.Signing.Main.hintFigure

end Glaze.Finer.Signing
