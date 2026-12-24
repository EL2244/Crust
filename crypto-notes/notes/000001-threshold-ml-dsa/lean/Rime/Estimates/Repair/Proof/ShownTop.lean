import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Estimates.Proof.ShownNoise
import Rime.Estimates.Repair.Proof.ShownDraw
import Rime.Estimates.Repair.Proof.ShownJoin
import Rime.Estimates.Repair.Proof.ShownKeep
import Shared.Circuit.Base1
namespace Rime.Estimates.Repair.Shown
open Rime.Estimates.Shown
theorem shows : Shows := fun ρ W C' c B h0 ht hC => (draws ρ W C' c B).trans (joins noises keeps ρ W C' c B h0 ht hC)
end Rime.Estimates.Repair.Shown
