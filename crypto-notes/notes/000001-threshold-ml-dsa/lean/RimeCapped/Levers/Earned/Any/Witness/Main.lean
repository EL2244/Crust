import RimeCapped.Levers.Earned.Any.Witness.Rows
import RimeCapped.Levers.Earned.Any.Witness.Admit
/-! # Witnesses for earned responses with levers, for any signer set -/
namespace RimeCapped.Levers.Earned.AnySet.Witness
theorem rowsLive : Wit.RowsLive := Wit.rowsLive
theorem rowsAdmit : Wit.RowsAdmit := Wit.rowsAdmit
theorem halved : Wit.Halved := Wit.halved
theorem answers : Wit.Answers := Wit.answers
end RimeCapped.Levers.Earned.AnySet.Witness
