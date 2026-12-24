import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Games.Bridge.StockSpec
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
namespace Shared.Games.Roster.Core.Stock
open Classical Finset Function Common

theorem encode_length (pk : Groups.Stock.Key) : pk.encode.length = 2592 := by
  simp only [Groups.Stock.Key.encode_form, bitPack, List.length_append, List.length_ofFn]
end Shared.Games.Roster.Core.Stock
