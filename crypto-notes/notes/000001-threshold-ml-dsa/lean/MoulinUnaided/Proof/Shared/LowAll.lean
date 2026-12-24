import Moulin.Proof.Engine.WholeOver
import Moulin.Proof.Majority.Roster.HalfAll
import Moulin.Proof.Majority.Roster.Hub
import Moulin.Proof.Majority.Roster.Hubs
import Moulin.Proof.Majority.String.AfterAll
import MoulinUnaided.Proof.Shared.Cover
import MoulinUnaided.Proof.Shared.LaxAll
import MoulinUnaided.Proof.Shared.NumberLift
import MoulinUnaided.Proof.Whole.Crs.All
import MoulinUnaided.Proof.Whole.Crs.Name
import MoulinUnaided.Proof.Whole.Crs.Swap
open Common Moulin.Proof MoulinUnaided.Box MoulinUnaided.Layout MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.PadLayer MoulinUnaided.Whole.Parts.Layouts
namespace MoulinUnaided.Whole.Parts
open MoulinUnaided.Box MoulinUnaided.Join Moulin.Engine
theorem annexed (G : Box.Setup) (t : Moulin.Engine.Task (eng G)) (ht : t.Ok) : (placing (kindOf t)).Ok (kindOf t) :=
  Layouts.parts.annex _ (valid ht)
theorem fits (G : Box.Setup) (nb : ℕ) : (rules G nb).Ok :=
  numbers.2.1 _ _ (Layouts.parts.fitted _ placing G.cls (annexed G) nb)
theorem carried : Carried := fun G α last =>
  let ⟨a, b, c, d⟩ := ProtocolLayer.carried CheckKeys.claims.1 relaxes G α last
  ⟨a, b, c, fun ι Y ring k => ⟨(d ι Y ring k).2, fun nb ok => (d ι Y ring k).1 ok (annexed G) nb⟩⟩
attribute [local irreducible] Layer.run in
theorem low : Low where
  gives := Engine.Shared.givesLax
  hubs := Maj.hubs
  fits := fits
  named := CrsLayer.named
  swap := swaps
  committed := committed
  coins := CrsLayer.passing
  stored := KeyStore.stored
  carried := carried
  covers := Fact.mk covers
  hidden := Half.claims.1
  simulated := Half.claims.2.1
  halves := Half.claims.2.2.1
  binds := CheckKeys.claims.2.2.2
  padded := PadLayer.claims.2.2.1
  pads := PadLayer.claims.2.2.2
end MoulinUnaided.Whole.Parts
