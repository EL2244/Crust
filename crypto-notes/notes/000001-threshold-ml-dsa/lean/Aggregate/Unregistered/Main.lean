import Aggregate.Unregistered.Proof.Circuit
import Aggregate.Unregistered.Proof.Complete
import Aggregate.Unregistered.Proof.Headline
import Aggregate.Unregistered.Proof.Target
/-! The theorems on two-layer Moraine for unregistered keys. The claims stand in `Aggregate.Unregistered.Statement` and the files below it. -/
namespace Aggregate.Unregistered
theorem headline : Headline :=
  Proof.headline
theorem headlineQuantum : HeadlineQuantum :=
  Proof.headlineQuantum
theorem fidelity : Fidelity :=
  Proof.fidelity
theorem below : Below :=
  Proof.below
theorem joined : Joined :=
  Proof.joined
theorem events : Events :=
  Proof.events
theorem idealHash : IdealHash :=
  Proof.idealHash
theorem joinedQuantum : JoinedQuantum :=
  Proof.joinedQuantum
theorem realTarget : RealTarget :=
  Proof.realTarget
theorem plain : Plain :=
  Proof.plain
theorem complete : Complete :=
  Proof.complete
theorem roots : Roots :=
  Proof.roots
theorem chained : Chained :=
  Proof.chained
end Aggregate.Unregistered
