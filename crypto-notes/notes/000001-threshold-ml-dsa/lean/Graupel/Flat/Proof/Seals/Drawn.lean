import Graupel.Flat.Proof.Seals.Via
import Graupel.Proof.UpFresh
/-! # Flat Graupel: noise that is read once is fresh noise -/
noncomputable section
namespace Graupel.Flat
open Classical Finset Function Common
open Common.Hop (lower)
open Graupel.Proof.Up (once_le drawing)

theorem drawn : Drawn := fun E F T C B => by
  refine (once_le (V := PrfCall.Ans) (fun c => c.2.dist) (holders F T C) B).trans (le_of_eq (congrArg (Game.chance · B) ?_))
  simp only [Game.on, lower, holders, sums, summer, via_map, via_dealing, via_code, via_summing, via_added,
    via_forges, via_call, drawing, via_sample]
end Graupel.Flat
