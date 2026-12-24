import Glaze.Game.Fixed.Main
import Glaze.Game.Closed.Main
import Glaze.Game.Statement.ClosedCode
import Glaze.Game.Proof.Fixed.Code
import Glaze.Game.Proof.Fixed.KeepSeries
import Glaze.Game.Proof.Fixed.Masses
import Glaze.Game.Proof.Fixed.Newton
import Glaze.Game.Proof.Fixed.TailSeries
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
theorem codePrinted : CodePrinted := codePrinted_of sampledPrinted codeMeets
attribute [local irreducible] OnWire.reduce OnWire.total OnWire.forgery Common.Law.Calls All.unseeded Draws.recast hardness in
theorem closedCode : ClosedCode := by
  intro reciprocal root start ρ row L Qa Qs q₀ qM a s Γ n D cap oneKey d C R Qr Φ r U j A m q sub hB hA B
  have meets := codeMeets ρ row reciprocal root start
  obtain ⟨x, -, -, sp⟩ := written_specified row L a s cap
  refine ⟨Closed.Main.allParts ρ row L Qa Qs q₀ qM a s cap _ oneKey d C R Qr Φ r U j A m q meets sub hB hA, fun o k =>
    Common.Law.calls_mono ((All.Main.secure _ _ _ oneKey d C R { Numbers.proved Qa Qs q₀ qM with R := x } Qr Φ r U j A m q sp (by positivity)
      (finer.trans (by norm_num)) meets sub hB hA cap).2 o k) ?_⟩
  simp only [n, Numbers.proved, Numbers.total, Numbers.extracted, Numbers.realized, Numbers.calls]; omega

end Glaze.Game.Fixed.Main
