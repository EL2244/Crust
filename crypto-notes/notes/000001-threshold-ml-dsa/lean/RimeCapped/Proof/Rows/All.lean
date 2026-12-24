import RimeCapped.Proof.Rows.Binomial
import RimeCapped.Proof.Rows.Costs
import RimeCapped.Proof.Rows.Figures
import RimeCapped.Proof.Rows.GridNum
import RimeCapped.Proof.Rows.Offers
import RimeCapped.Proof.Rows.Smooth
import RimeCapped.Proof.Rows.Tails
/-! # The claims on the eight rows -/
namespace RimeCapped.Rows

theorem costs : Costs := costs_of tails narrow offers_le
theorem rowsFit : RowsFit := rowsFit_of smooth coarse fine levels costs
theorem offers : Offers := offers_le
theorem losses : Losses := losses_of offers_le top narrow costs
theorem figures (h : Unforgeable) : Figures := figures_of h rowsFit offers_le top costs
end RimeCapped.Rows
