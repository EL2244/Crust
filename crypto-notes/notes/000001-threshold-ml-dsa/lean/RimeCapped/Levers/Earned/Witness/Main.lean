import RimeCapped.Levers.Earned.Witness.Rows
import RimeCapped.Levers.Earned.Witness.Answers
/-! # Witnesses and controls for earned responses with levers -/
namespace RimeCapped.Levers.Earned.Witness
theorem rowsLive : Wit.RowsLive := Wit.rowsLive
theorem rowsAdmit : Wit.RowsAdmit := Wit.rowsAdmit
theorem wins : Wit.Wins := Wit.wins
theorem answers : Wit.Answers := Wit.answers
theorem halved : Wit.Halved := Wit.halved
end RimeCapped.Levers.Earned.Witness
