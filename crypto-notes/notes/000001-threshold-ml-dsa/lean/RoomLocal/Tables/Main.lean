import RoomLocal.Tables.Proof.All
import RoomLocal.Tables.Proof.Costs
/-! # Local tests on finer cells: the 23 rows and their tables -/
namespace RoomLocal

theorem rowsFit : RowsFit := Tables.Proof.rowsFit
theorem tables : Tables := Tables.Proof.tables
theorem costs : Costs := Tables.Proof.costs
theorem lost : Lost := Tables.Proof.lost

end RoomLocal
