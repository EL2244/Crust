import Graupel.Ending.Statement
import Common.Ladder.Main
import Common.LowBits.Main
/-! # The top theorems on the term of key-only forgery -/
namespace Graupel.Ending
open Common
theorem toLattices : ToLattices := fun B => (Ladder.Main.keyOnlyForgery .rom true Stock.key 55 B).1 Ladder.Main.worlds.1.1
theorem toStock : ToStock := fun B L pre S low high =>
  (LowBits.Main.keyOnly .rom true Stock.key L B).trans_le (((LowBits.Main.forStockKeys L low high).1 pre S _ _).1.trans
    (add_le_add_right LowBits.Main.total _))
end Graupel.Ending
