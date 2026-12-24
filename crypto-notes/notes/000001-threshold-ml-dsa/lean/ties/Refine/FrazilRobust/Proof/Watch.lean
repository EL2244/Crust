import Refine.FrazilRobust.Proof.Watch.New
import Refine.FrazilRobust.Proof.Watch.Round
import Refine.FrazilRobust.Proof.Watch.Commit
import Refine.FrazilRobust.Proof.Ahead.Laws
namespace Refine.FrazilRobust.Proof
open frazil_robust (Ext)
open Aeneas.Std.WP
theorem watches_holds [Ext] : Watches := fun _ E _ G => ⟨Watcher.new_spec E G, Watcher.last_eq, fun w R active got x y F e =>
  spec_mono (Watcher.round_spec E G (Watcher.committed_spec E G) w R active got F x y e) fun ⟨_, _⟩ h => h⟩
end Refine.FrazilRobust.Proof
