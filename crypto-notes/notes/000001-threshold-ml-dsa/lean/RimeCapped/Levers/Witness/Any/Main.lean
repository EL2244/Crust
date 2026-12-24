import RimeCapped.Levers.Witness.Any.Signs
import RimeCapped.Levers.Witness.Any.Stock
/-! # Witnesses and controls for two counts with three levers, for any signer set -/
namespace RimeCapped.Levers.Any.Witness
theorem samplers : Wit.Samplers := Wit.samplers
theorem stockFits : Wit.StockFits := Wit.stockFits
theorem shares : Wit.Shares := fun _ k S h => ⟨Wit.answering_sum k S h, fun i hi => (Wit.rest_split k S i).trans (by rw [if_pos hi])⟩
theorem tied : Wit.Tied := Wit.tied
theorem agrees : Wit.Agrees := Wit.agrees
theorem wins : Wit.Wins := Wit.wins
theorem refused : Wit.Refused := Wit.refused
theorem rowsLive : Wit.RowsLive := Wit.rowsLive
theorem rowsAdmit : Wit.RowsAdmit := Wit.rowsAdmit
theorem rowsSign : Wit.RowsSign := Wit.rowsSign
end RimeCapped.Levers.Any.Witness
