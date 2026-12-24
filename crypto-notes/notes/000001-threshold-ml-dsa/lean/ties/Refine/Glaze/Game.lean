import Refine.Glaze.Proof.Game.Main
import Refine.Glaze.Proof.Game.Form
import Refine.Glaze.Proof.Game.Laws
import Refine.Glaze.Proof.Game.Precise
import Refine.Glaze.Proof.Game.Series
import Refine.Glaze.Proof.Game.Serves
import Refine.Glaze.Proof.Game.Sharp
import Refine.Glaze.Proof.Shape.Centred
import Refine.Glaze.Proof.Shape.InGame
import Refine.Glaze.Proof.Listed.Load
import Refine.Glaze.Proof.Start.Code
import Refine.Glaze.Proof.Start.Sharp
import Glaze.Game.Fixed.Main
/-! # The top of the join between the crate glaze and the game -/
namespace Refine.Glaze
theorem plays : Play.Claim := ⟨Play.follows, Play.parts, Play.sameForm, Play.samePrograms, Play.sameSeries, Play.precise,
  Play.laws, Play.serves⟩
theorem sharpSeries : Play.Sharpened ∧ Play.Tabled := ⟨Play.sharpened, fun ρ h t s =>
  Play.precise.2 ρ t _ (Play.sharpened ρ t s) (Glaze.Game.Fixed.Main.programsMeet ρ h _ (Play.sharpened ρ t s))⟩
theorem startsServe : Play.StartsServe := Play.serve Start.sharp
theorem shaped : Play.Shapes ∧ Play.Tests ∧ Play.Loaded ∧ Play.Printed :=
  have h : Play.Shapes := Play.shapes ⟨Start.computes, Start.sharp⟩
  ⟨h, Play.tests h Listed.claim.1.2 Listed.claim.2.1 Listed.claim.2.2.1, Play.loaded_of h Listed.claim.2.1 Listed.claim.2.2.1 Listed.claim.2.2.2.2.2, Play.printed_holds sharpSeries.2⟩
theorem loadedParts : Play.LoadedParts := Play.loadedParts_of Listed.claim.2.2.2.2.2 shaped.2.2.1
theorem inGame : Play.InGame := Play.inGame shaped.2.2.2
theorem centresNear : Play.Centred := Play.centred
theorem centresAll : Play.CentredAll := Play.centredAll
end Refine.Glaze
