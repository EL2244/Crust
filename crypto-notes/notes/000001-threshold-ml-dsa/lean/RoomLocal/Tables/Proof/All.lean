import RoomLocal.Tables.Proof.Rows.RampNarrow
import RoomLocal.Tables.Proof.Rows.RampWide
import RoomLocal.Tables.Proof.Rows.PartsNarrowA
import RoomLocal.Tables.Proof.Rows.PartsNarrowB
import RoomLocal.Tables.Proof.Rows.PartsWideA
import RoomLocal.Tables.Proof.Rows.PartsWideB
import RoomLocal.Tables.Proof.Rows.StockLeast
import RoomLocal.Tables.Proof.Rows.Stock
/-! # The claims on all rows -/
namespace RoomLocal.Tables.Proof
set_option maxRecDepth 100000

theorem holds : ∀ r ∈ rows, Holds r := by
  simp only [rows, List.forall_mem_cons]
  exact ⟨ramp17of25NarrowHolds, ramp17of25FamilyNarrowHolds, ramp13of19NarrowHolds, ramp9of13NarrowHolds, ramp7of10NarrowHolds,
    ramp17of25WideHolds, ramp17of25FamilyWideHolds, ramp13of19WideHolds, ramp9of13WideHolds, ramp7of10WideHolds,
    parts13of25NarrowHolds, parts17of25NarrowHolds, parts9of17NarrowHolds, parts13of19NarrowHolds, parts5of9NarrowHolds,
    parts7of10NarrowHolds, parts13of25WideHolds, parts17of25WideHolds, parts9of17WideHolds, parts13of19WideHolds,
    stock3of5Holds, stock5of9Holds, stock7of10Holds, List.forall_mem_nil _⟩
theorem rowsFit : RowsFit := ⟨by decide, by decide +kernel⟩
theorem tables : Tables := fun r hr =>
  let ⟨p, _, a, F, _⟩ := holds r hr
  ⟨p, fun g hg => let ⟨G, b, c⟩ := F g hg; ⟨G, b.trans (ENNReal.ofReal_le_ofReal a), c⟩⟩
theorem lost : Lost := fun r hr => let ⟨_, ξ, _, F, c⟩ := holds r hr; ⟨ξ, _, F, c⟩
end RoomLocal.Tables.Proof
