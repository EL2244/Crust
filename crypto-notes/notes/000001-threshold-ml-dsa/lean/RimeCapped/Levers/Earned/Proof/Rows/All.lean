import RimeCapped.Levers.Earned.Proof.Rows.Grids
import RimeCapped.Levers.Earned.Proof.Rows.Levels
import RimeCapped.Levers.Earned.Proof.Rows.Costs
import RimeCapped.Levers.Earned.Proof.Rows.Figures
/-! # The claims on rows 1 and 2 -/
namespace RimeCapped.Levers.Earned.Rows

theorem costs : Costs := costs_of offers_le
theorem rowsFit : RowsFit := rowsFit_of smooth coarse fine levels costs
theorem figures (h : Earned.Unforgeable) : Figures := figures_of h rowsFit offers_le last costs
end RimeCapped.Levers.Earned.Rows
