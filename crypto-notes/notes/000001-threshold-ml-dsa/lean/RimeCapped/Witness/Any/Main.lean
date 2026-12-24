import RimeCapped.Witness.Any.Books
import RimeCapped.Witness.Any.Samplers
import RimeCapped.Witness.Any.Small
import RimeCapped.Witness.Any.Shares
import RimeCapped.Witness.Any.Wins
import RimeCapped.Witness.Any.HonestSigns
import RimeCapped.Witness.Any.Apart
import RimeCapped.Witness.Any.Controls
import RimeCapped.Witness.Any.Guard
import RimeCapped.Witness.Any.Adds
import RimeCapped.Witness.Any.Near
/-! # Witnesses and controls for Rime under two counts, for any signer set -/
namespace RimeCapped.Any.Witness
theorem booksKeep : Wit.BooksKeep := Wit.booksKeep
theorem samplers : Wit.Samplers := Wit.samplers
theorem smallFits : Wit.SmallFits := Wit.smallFits
theorem shares : Wit.Shares := Wit.shares
theorem tied : Wit.Tied := Wit.tied
theorem wins : Wit.Wins := Wit.wins
theorem agrees : Wit.Agrees := Wit.agrees
theorem signs : Wit.Signs := Wit.signs'
theorem apart : Wit.Apart := Wit.apart
theorem unmasked : Wit.Unmasked := Wit.unmasked
theorem cancels : Wit.Cancels := Wit.cancels
theorem untagged : Wit.Untagged := Wit.untagged
theorem guarded : Wit.Guarded := Wit.guarded
theorem adds : Wit.Adds := Wit.adds
theorem rowsLive : Wit.RowsLive := Wit.rowsLive
theorem rowsAdmit : Wit.RowsAdmit := Wit.rowsAdmit
theorem refused : Wit.Refused := Wit.refused
theorem outside : Wit.Outside := Wit.outside
theorem whenever : Wit.Whenever := Wit.whenever
theorem rowsPlayed : Wit.RowsPlayed := Wit.rowsPlayed
end RimeCapped.Any.Witness
