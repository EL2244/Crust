import RimeCapped.Levers.Earned.Any.Witness.Sign.Counts
/-! # Witnesses for earned responses with levers, for any signer set: an honest run -/
namespace RimeCapped.Levers.Earned.AnySet.Witness
theorem rowsSign : Wit.RowsSign := Any.Wit.Earns.rowsSign
theorem rowsPinned : Wit.RowsPinned := Any.Wit.Earns.rowsPinned
end RimeCapped.Levers.Earned.AnySet.Witness
