import CorrelatedParts.Statement
import CorrelatedParts.Proof.KeyOnly
import CorrelatedParts.Proof.Costs
import CorrelatedParts.Proof.Tables.All
/-! # The all-live signer on correlated parts: the claims -/
namespace CorrelatedParts

theorem hiddenSum : HiddenSum := Proof.hiddenSum
theorem hiddenVector : HiddenVector := Proof.hiddenVector
theorem shortest : Shortest := Proof.shortest
theorem seeded : Seeded := Proof.seeded
theorem redraw : Redraw := Proof.redraw
theorem embeds : Embeds := Proof.embeds
theorem splits : Splits := Proof.splits
theorem lifts : Lifts := Proof.lifts
theorem tests : Tests := Proof.tests
theorem responses : Responses := Proof.responses
theorem costs : Costs := Proof.costs
theorem rowsFit : RowsFit := Proof.rowsFit
theorem tables : Tables := Tables.tables
theorem lost : Lost := Tables.lost
theorem keyOnly : KeyOnly := Proof.keyOnly
theorem roomRows : RoomRows := Proof.roomRows

end CorrelatedParts
