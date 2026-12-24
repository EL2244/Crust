import RimeCapped.Levers.Proof.Rows.Grids
import RimeCapped.Levers.Proof.Rows.Levels
import RimeCapped.Levers.Proof.Rows.Offers
import RimeCapped.Levers.Proof.Rows.Costs
import RimeCapped.Levers.Proof.Rows.Figures
/-! # The claims on rows 33 to 36 -/
namespace RimeCapped.Levers.Rows

theorem costs : Costs := costs_of offers_le
theorem rowsFit : RowsFit := rowsFit_of smooth coarse fine levels costs
theorem losses : Losses := losses_of offers_le last costs
theorem figures (h : Unforgeable) : Figures := figures_of h rowsFit offers_le last costs
end RimeCapped.Levers.Rows
