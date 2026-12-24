import Glaze.Finer.Game.Fixed.Main
import Glaze.Finer.Game.Proof.Fixed.Code
import Glaze.Finer.Game.Proof.Fixed.KeepSeries
import Glaze.Finer.Game.Proof.Fixed.Masses
import Glaze.Finer.Game.Proof.Fixed.Newton
import Glaze.Finer.Game.Proof.Fixed.TailSeries
-- A copy of `Glaze.Game.Fixed.Series` for cells of 11 bits and more signers.
/-! # Glaze with the series and the Newton steps of the code: the theorems -/
namespace Glaze.Game.Fixed.Main

theorem normalSeries : NormalSeries := Fixed.normalSeries
theorem radiusSeries : RadiusSeries := Fixed.radiusSeries
theorem keepSeries : KeepSeries := Fixed.keepSeries
theorem newtonSteps : NewtonSteps := Fixed.newtonSteps
theorem seriesSharp : SeriesSharp := seriesSharp_of normalSeries radiusSeries keepSeries newtonSteps
theorem startsExist : StartsExist := Fixed.startsExist
theorem massesPrinted : MassesPrinted := Fixed.massesPrinted
theorem codeMeets : CodeMeets := codeMeets_of programsMeet seriesSharp

end Glaze.Game.Fixed.Main
