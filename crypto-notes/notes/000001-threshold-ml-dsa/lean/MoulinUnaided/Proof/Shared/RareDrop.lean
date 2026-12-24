import Moulin.Proof.Majority.Keep.Digest
import MoulinUnaided.Proof.Shared.RarePlan
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Fourth
open Classical
open Finset hiding val
open scoped ENNReal
open _root_.Common (avg)
open Common.Hop (val)
open Common.Hop (avg_le_avg)
open Shared.Gauss.Tool.Hyb (val_ret val_draw val_bind' avg_const avg_mono)
open MoulinUnaided.Whole.LatticeCommit (Reply)
open MoulinUnaided.Whole.SeedLayer (Taking)
open MoulinUnaided.Whole.KeyStore (Source Store numbers)
variable {G : Setup} {D : Finset (Fin 256)} {s : Store D G}
  {y : Crs (naming D G).N} {x : Fin 256}

theorem keys_dropped : keysOf (dropped x s, y) = keysOf (s, y) := funext fun i => by rcases i with _ | _ <;> rfl
end MoulinUnaided.Whole.CrsLayer.Fourth
