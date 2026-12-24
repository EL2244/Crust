import RimeCapped.Levers.Proof.Any.Rows.Costs
import RimeCapped.Levers.Proof.Any.Rows.Figures
import RimeCapped.Levers.Proof.Any.Rows.Fit
import RimeCapped.Levers.Proof.Any.Rows.Grids
import RimeCapped.Levers.Proof.Any.Rows.Levels
/-! # The claims on rows 41 to 49 -/
namespace RimeCapped.Levers.Any.Rows

theorem rowsFit : RowsFit := rowsFit_of smooth coarse fine levels clip rests
theorem costs : Costs := costs_of rowsFit offers_le
theorem losses : Losses := losses_of offers_le last costs
theorem figures (h : Unforgeable) : Figures := figures_of h rowsFit offers_le last costs
end RimeCapped.Levers.Any.Rows
