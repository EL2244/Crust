import Ml87.Glaze.Game.Closed.Code
import Ml87.Glaze.Game.Closed.Published
import Ml87.Glaze.Game.Witness.Sizes
/-! # Glaze at ML-DSA-87: the bound for a named dealer and a written sampler -/
namespace Ml87.Glaze
open _root_.Glaze

theorem Closed.overCoins : Game.Closed := Game.Closed.Main.overCoins
theorem Closed.allParts : Game.ClosedAll := Game.Closed.Main.allParts
theorem Closed.allPrinted : Game.ClosedPrinted := Game.Closed.Main.allPrinted
theorem Closed.factorOverCoins : Game.FactorOverCoins := Game.Closed.Main.factorOverCoins
theorem Closed.factorPrinted : Game.FactorPrinted := Game.Closed.Main.factorPrinted
theorem Closed.publishedOverCoins : Game.PublishedOverCoins := Game.Closed.Main.publishedOverCoins
theorem Closed.publishedPrinted : Game.PublishedPrinted := Game.Closed.Main.publishedPrinted
theorem Fixed.closedCode : Game.ClosedCode := Game.Fixed.Main.closedCode
theorem Closed.eachSizeSigns : Game.EachSizeSigns := Game.Witness.eachSizeSigns

end Ml87.Glaze
