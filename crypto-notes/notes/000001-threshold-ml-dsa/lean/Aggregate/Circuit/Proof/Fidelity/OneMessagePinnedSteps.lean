import Aggregate.Circuit.Proof.Fidelity.PinnedSteps
import Aggregate.Circuit.Statement.Fidelity.OneMessagePinned

open Classical

namespace Aggregate.Iop.Fidelity.OneMessagePinned

open Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fidelity.PinsTie Aggregate.Iop.InnerGame Aggregate.Iop.Fidelity.Pinned
open Aggregate.Iop.Fields (K E4)

theorem steps_sound : ∀ x ∈ classes, Sound (kind x).len (kind x).steps := by decide +kernel

theorem steps_lead : ∀ x ∈ classes, (lead (kind x).steps).1 = 0 := by decide +kernel

theorem sites_at : ∀ x ∈ classes, (sites 0 (kind x).len (kind x).steps).map (fun y => (y.1, y.2.1)) =
    (((outline x.pins (firstBoundary (bare x))).map Prod.fst).zipIdx.drop 2).map fun t => (t.2, t.1) := by
  decide +kernel

end Aggregate.Iop.Fidelity.OneMessagePinned
