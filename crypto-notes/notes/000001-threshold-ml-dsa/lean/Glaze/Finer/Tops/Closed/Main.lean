import Glaze.Finer.Game.Closed.Code
/-! # Glaze at ML-DSA-65 with cells of 11 bits: the bound for a named dealer and a written sampler -/
namespace Glaze.Finer
open _root_.Glaze

theorem Closed.overCoins : _root_.Glaze.Game.Closed := _root_.Glaze.Game.Closed.Main.overCoins
theorem Closed.allParts : _root_.Glaze.Game.ClosedAll := _root_.Glaze.Game.Closed.Main.allParts
theorem Closed.allPrinted : _root_.Glaze.Game.ClosedPrinted := _root_.Glaze.Game.Closed.Main.allPrinted
theorem Closed.factorOverCoins : _root_.Glaze.Game.FactorOverCoins := _root_.Glaze.Game.Closed.Main.factorOverCoins
theorem Closed.factorPrinted : _root_.Glaze.Game.FactorPrinted := _root_.Glaze.Game.Closed.Main.factorPrinted
theorem Fixed.closedCode : _root_.Glaze.Game.ClosedCode := _root_.Glaze.Game.Fixed.Main.closedCode

end Glaze.Finer
