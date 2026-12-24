import Ml87.Glaze.Centred.Game.Fixed.Main
import Ml87.Glaze.Centred.Game.Proof.Fixed.Code
import Ml87.Glaze.Centred.Game.Proof.Fixed.KeepSeries
import Ml87.Glaze.Centred.Game.Proof.Fixed.Masses
import Ml87.Glaze.Centred.Game.Proof.Fixed.Newton
import Ml87.Glaze.Centred.Game.Proof.Fixed.TailSeries
-- A copy of `Glaze.Centred.Game.Fixed.Series` at the constants of ML-DSA-87.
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
