import Moulin.Proof.Engine.Inner
import MoulinUnaided.Whole.Parts.Caps
noncomputable section
namespace MoulinUnaided.Whole.Parts.Sizes.Solvers
open Classical Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Code)
open MoulinUnaided.Engine.Shared (simulator solving)
open MoulinUnaided.Whole.Pairwise.KemCode (Val)
open MoulinUnaided.Whole.Pairwise.OnHosts (Slot Up)
open MoulinUnaided.Whole.Pairwise.OnHosts.KemCode (toKem toTable toPair)
open MoulinUnaided.Whole.DigestLayer.OnHosts (coded asked)
open MoulinUnaided.Whole.Relaxed (keeping)
open MoulinUnaided.Whole.SeedLayer (Taking pulled)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (Supply text naming)
open Common (Layer Sends onBelow)
open Common.Hop (Solver)
open Moulin.Proof.Box (X)
open Moulin.Proof.FirmUp (Book)
variable {G : Setup} (k : Kit G)

def making (k : Kit G) : ℕ := k.c * (k.N.count + Fintype.card (Slot k.N))
def work (k : Kit G) : ℕ := 2048 + 1020 * k.c + 6 * making k

end MoulinUnaided.Whole.Parts.Sizes.Solvers
