import RimeCapped.Levers.Witness.OffsetShort
import RimeCapped.Levers.Witness.Controls
import RimeCapped.Levers.Witness.Algebra
import RimeCapped.Levers.Witness.Wins
import RimeCapped.Levers.Proof.Share.Main
/-! # Witnesses and controls for two counts with three levers -/
namespace RimeCapped.Levers.Witness
theorem samplers : Wit.Samplers := Wit.samplers
theorem rowsLive : Wit.RowsLive := Wit.rowsLive_of Share.fitShare
theorem rowsAdmit : Wit.RowsAdmit := Wit.rowsAdmit
theorem tied : Wit.Tied := Wit.tied
theorem sums : Wit.Sums := Wit.sums
theorem passes : Wit.Passes := Wit.passes
theorem signs : Wit.Signs := Wit.signs
theorem agrees : Wit.Agrees := Wit.agrees
theorem rowsSign : Wit.RowsSign := Wit.rowsSign_of Share.fitShare
theorem offShort : Wit.File.OffShort := Wit.File.offShort
theorem offSigns : Wit.File.OffSigns := Wit.File.offSigns_of rowsSign
theorem wins : Wit.Wins := Wit.wins
theorem named : Wit.Named := Wit.named
theorem steered : Wit.Steered := Wit.steered
theorem armed : Wit.Armed := Wit.armed
theorem known : Wit.Known := Wit.known
end RimeCapped.Levers.Witness
