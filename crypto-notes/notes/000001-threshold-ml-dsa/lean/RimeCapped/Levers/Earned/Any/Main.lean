import RimeCapped.Levers.Earned.Any.Proof.Game
import RimeCapped.Levers.Earned.Any.Proof.Rows.All
import RimeCapped.Levers.Any.Main
/-! # The top theorems on earned responses with levers, for any signer set -/
namespace RimeCapped.Levers.Earned.AnySet.Main
/-- The counting lemma at each holder. -/
theorem counts : Counts := AnySet.counts
/-- An adversary with few requests for Open keeps the counts. -/
theorem rationed : Rationed := AnySet.rationed
/-- From earned responses to two counts. -/
theorem toCounts : ToCounts := toCounts_holds
/-- Theorem 1 for any signer set. -/
theorem unforgeable : Unforgeable := unforgeable_of Any.Main.unforgeable Any.Main.unforgeableContinuous
/-- The calls of the hash that the reductions make. -/
theorem hosts : Hosts := hosts_of Any.Main.hosts
/-- Row 5 meets the premises, with the printed figures. -/
theorem rows : RowsFit ∧ Widths := ⟨Rows.rowsFit, Rows.widths⟩
/-- Theorem 1 in numbers. -/
theorem figures : Figures := Rows.figures unforgeable
end RimeCapped.Levers.Earned.AnySet.Main
