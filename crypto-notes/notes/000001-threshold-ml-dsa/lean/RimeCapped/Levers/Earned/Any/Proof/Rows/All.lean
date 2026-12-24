import RimeCapped.Levers.Earned.Any.Proof.Rows.Costs
import RimeCapped.Levers.Earned.Any.Proof.Rows.Figures
import RimeCapped.Levers.Earned.Any.Proof.Rows.Fit
import RimeCapped.Levers.Earned.Any.Proof.Rows.Grids
import RimeCapped.Levers.Earned.Any.Proof.Rows.Levels
/-! # The claims on row 5 -/
namespace RimeCapped.Levers.Earned.AnySet.Rows

theorem fits : Fits := rowsFit_of smooth coarse fine levels clip rests
theorem rowsFit : RowsFit := Rows.rowsFit_of' fits fun r hr => (plain r hr).2.2.1
theorem figures (h : AnySet.Unforgeable) : AnySet.Figures := figures_of h rowsFit offers_le last (costs_of fits offers_le)
end RimeCapped.Levers.Earned.AnySet.Rows
