import RimeCapped.Levers.Earned.Proof.Game
import RimeCapped.Levers.Earned.Proof.Rows.All
import RimeCapped.Levers.Main
/-! # The top theorems on earned responses with levers, for one signer set -/
namespace RimeCapped.Levers.Earned.Main
/-- The counting lemma in the game. -/
theorem counts : Counts := Earned.counts
/-- An adversary with few requests for Open keeps the counts. -/
theorem rationed : Rationed := Earned.rationed
/-- From earned responses to two counts. -/
theorem toCounts : ToCounts := toCounts_holds
/-- Theorem 1 for one signer set. -/
theorem unforgeable : Unforgeable := unforgeable_of Levers.Main.unforgeable Levers.Main.unforgeableContinuous
/-- The calls of the hash that the reductions make. -/
theorem hosts : Hosts := hosts_of Levers.Main.hosts
/-- Rows 1 and 2 meet the premises, with the printed figures. -/
theorem rows : RowsFit := Rows.rowsFit
/-- Theorem 1 in numbers. -/
theorem figures : Figures := Rows.figures unforgeable
end RimeCapped.Levers.Earned.Main
