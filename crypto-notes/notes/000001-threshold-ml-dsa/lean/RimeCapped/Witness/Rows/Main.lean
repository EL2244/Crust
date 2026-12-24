import RimeCapped.Witness.Guard
import RimeCapped.Witness.Unwrapped
import RimeCapped.Witness.Near
import RimeCapped.Witness.Stock
/-! # Further witnesses for Rime under two counts: the rows, stock pieces and the guards -/
namespace RimeCapped.Witness
theorem guarded : Wit.Guarded := Wit.guarded
theorem unwrapped : Wit.Unwrapped := Wit.unwrapped
theorem rowsLive : Wit.RowsLive := Wit.rowsLive
theorem rowsAdmit : Wit.RowsAdmit := Wit.rowsAdmit
theorem rowsSign : Wit.RowsSign := Wit.rowsSign_of Wit.rowsAdmit
theorem stockFits : Wit.StockFits := Wit.stockFits
theorem rowsOverdrawn : Wit.RowsOverdrawn := Wit.rowsOverdrawn
theorem outside : Wit.Outside := Wit.outside
theorem whenever : Wit.Whenever := Wit.whenever
theorem rowsPlayed : Wit.RowsPlayed := Wit.rowsPlayed
end RimeCapped.Witness
