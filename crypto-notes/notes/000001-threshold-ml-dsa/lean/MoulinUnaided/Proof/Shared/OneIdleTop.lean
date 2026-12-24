import Moulin.Proof.Engine.EndCountCost
import Moulin.Proof.Majority.End.AimFlow
import Moulin.Proof.Majority.Keep.Digest
import MoulinUnaided.Proof.Shared.Low
import MoulinUnaided.Proof.Shared.OnePlan
import MoulinUnaided.Proof.Whole.Coins.RealFourLow
import MoulinUnaided.Proof.Whole.Committees.WideMid
import MoulinUnaided.Proof.Whole.Crs.Count
import MoulinUnaided.Whole.Coins.Setting
import MoulinUnaided.Whole.Parts.Caps
open MoulinUnaided.Layout MoulinUnaided.Whole.CrsLayer
noncomputable section
namespace MoulinUnaided.Whole.Parts.Sizes
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine
open MoulinUnaided.Whole.Relaxed (keeping)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.Draws.Quit (Only run_only run_none beside only_weigh)
open Moulin.Proof.Late.Quit (top only_boxing sign_zero)
open MoulinUnaided.Whole.Committees.Solvers (moves boxer leads_coins leads_boxing leads_keeping leads_own)
open Moulin.Proof.FirmUp (Book Plea)
open Common.Hop (tools)
open Common.Hop (leaves_map leaves_true)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α : Type} {s : Split G} {k : Kit G} {a : α}
attribute [local irreducible] crs Engine.Shared.trapdoors LatticeCommit.comKeys layoutOf placing
local instance : Fact CrsLayer.Passing := ⟨passing⟩

attribute [local irreducible] Layer.run
theorem boxed_only (x) {B : Inner G α} (h : ∀ i, Only (inLine G ·) (· = a) (B i)) (i) :
    Only (fun y => Join.Ask.isOra y.1) (· = a) (boxedOf (s.D x) k.nb B i) :=
  run_only (keeping (Keyed G (s.D x)) α) ((leads_keeping s x).profile tools) (fun _ h => h)
    (fun i => run_only (boxer s k.base x) ((leads_boxing s k.base x).profile tools) (fun _ h => h)
      (fun i => run_only (coinsOf (s.D x) k.nb) ((leads_coins s k.base x).profile tools) (fun _ h => h) h (Inv := fun _ => True) i
        trivial fun _ _ e _ => e) (Inv := fun _ => True) i
      (only_boxing (Layouts.cnt_string.bind (m := 0) fun s => (Shapes.cnt_planting _ fun _ _ => rfl).bind (m := 0)
        (f := fun π => pure ((i, s.withTrapdoor π), (s.withTrapdoor π, π), (⟨[], [], [], []⟩ : World (eng G)))) fun _ => trivial) _)
      fun _ _ e _ => e) (Inv := fun _ => True) i trivial fun _ _ e _ => e
end MoulinUnaided.Whole.Parts.Sizes
