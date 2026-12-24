import Moulin.Proof.Chain.Unroll
import Moulin.Proof.Engine.EndCountCost
import Moulin.Proof.Majority.Keep.Digest
import Moulin.Proof.Majority.Link.StringLaw
import MoulinUnaided.Proof.Shared.RowMid
import MoulinUnaided.Proof.Whole.Coins.RealOnly
import MoulinUnaided.Proof.Whole.Crs.Count
import MoulinUnaided.Whole.Coins.Setting
open MoulinUnaided.Layout MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Parts.Quit.Acting
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Draws.Quit
open Moulin.Engine
open MoulinUnaided.Whole.Relaxed (keeping)
open MoulinUnaided.Whole.SeedLayer (pulled)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (naming Supply)
open MoulinUnaided.Whole.Parts.Solvers
open Common.Hop (tools)
open Shared.Gauss.Core (leaves_any)
open Common.Hop (leaves_bind leaves_map)
open MoulinUnaided.Whole.Parts.Layouts (cnt_string)
open Moulin.Proof.Chain (toCore toOne toKey toSis)
open Moulin.Proof.Box (X)
set_option exponentiation.threshold 600
variable {G : Box.Setup} {α : Type} {k : Kit G} {a : α}
attribute [local irreducible] crs Engine.Shared.trapdoors comKeys layoutOf placing
local instance passes : Fact CrsLayer.Passing := ⟨passing⟩

variable
  {C : Unit → Prog (Act (upper (ProtocolLayer.face G))) (Reply (F := upper (ProtocolLayer.face G))) α}
  (hB : ∀ i, Only (acts G ·) (· = a) (C i))
include hB
theorem coinless_only (i) : Only (moves k ·) (· = a) ((toCoins k).run C i) :=
  run_only _ ((leads_coins k 2).profile tools) (fun _ h => h) hB (Inv := fun _ => True) i trivial fun _ _ e _ => e
end MoulinUnaided.Whole.Parts.Quit.Acting
