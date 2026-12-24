import Seed.Statement.EpochLate
import Seed.Statement.KeyLayout
/-! # Leaves that read a layout -/
noncomputable section
namespace Seed.Witness.EpochLate
open Classical Seed.Keys Seed.EpochReal
variable (w : World) (L : Phase.KeyLayout w.R w.Col' w.f) (e : L.sq = w.keys.slots)
  (hL : Phase.Holds L w.keys.kem w.keys.keys)
include e hL
/-- If the opened list holds the entries in a layout, a map from roots that reads the key in this layout gives the leaves.
Only a root that determines the keys, such as the list of leaves, has such a map. -/
theorem leaves_read {leaf : w.Root → w.R → Option Timelock.Ek} (h : ∀ y ω o u, leaf (w.keys.keys.base.root y ω o) u =
    if Phase.Keyed L.sq y u then some (rho fun l => ω (u, l), (L.get y o u).1) else none) : World.Leaves leaf :=
  fun y ω t u => (h ..).trans (e ▸ ite_congr rfl (fun c => by rw [hL y ω t u c]) fun _ => rfl)
end Seed.Witness.EpochLate
