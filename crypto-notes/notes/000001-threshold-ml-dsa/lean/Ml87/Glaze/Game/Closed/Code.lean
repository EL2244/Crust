import Ml87.Glaze.Game.Closed.Main
import Ml87.Glaze.Game.Statement.ClosedCode
-- A part of `Glaze.Game.Fixed.Series` at the constants of ML-DSA-87.
/-! # Glaze with a named dealer, a written sampler and the programs of the code: the theorem -/
namespace Glaze.Game.Fixed.Main

attribute [local irreducible] OnWire.reduce OnWire.total OnWire.forgery Common.Law.Calls All.unseeded Draws.recast hardness in
theorem closedCode : ClosedCode := by
  intro reciprocal root start ρ row L Qa Qs q₀ qM a s Γ n D cap oneKey d C R Qr Φ r U j A m q sub hB hA B
  obtain ⟨x, -, -, sp⟩ := written_specified row L a s cap
  have meets : (Γ.Δ.code reciprocal root).Meets (2 ^ (-44.4 : ℝ)) := fun t _ => codeMeets _ (sp.sized t) reciprocal root start
  refine ⟨Closed.Main.allParts ρ row L Qa Qs q₀ qM a s cap _ oneKey d C R Qr Φ r U j A m q meets sub hB hA, fun o k =>
    Common.Law.calls_mono ((All.Main.secure _ _ _ oneKey d C R { Numbers.proved Qa Qs q₀ qM with R := x } Qr Φ r U j A m q sp (by positivity)
      (finer.trans (by norm_num)) meets sub hB hA cap).2 o k) ?_⟩
  simp only [n, Numbers.proved, Numbers.total, Numbers.extracted, Numbers.realized, Numbers.calls]; omega

end Glaze.Game.Fixed.Main
