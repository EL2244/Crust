import RimeCapped.Proof.Any.Rows.Costs
import RimeCapped.Proof.Any.Rows.Figures
import RimeCapped.Proof.Any.Rows.Fit
import RimeCapped.Proof.Any.Rows.Levels
import RimeCapped.Proof.Any.Rows.Smooth
/-! # The claims on the nineteen rows -/
namespace RimeCapped.Any.Rows

theorem rowsFit : RowsFit := rowsFit_of smooth coarse fine levels clip rests
theorem offers : Offers := offers_le
theorem widths : Widths := widths_ok
theorem costs : Costs := costs_of rowsFit offers_le
theorem losses : Losses := losses_of offers_le top narrow costs
theorem figures (h : Unforgeable) : Figures := figures_of h rowsFit offers_le top costs
end RimeCapped.Any.Rows
