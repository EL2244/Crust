import Aggregate.RingForm.Proof.Complete
import Aggregate.RingForm.Proof.Form
import Aggregate.RingForm.Proof.Inner
import Aggregate.RingForm.Proof.Layers
import Aggregate.RingForm.Proof.Outer
/-! The theorems on two-layer Moraine with the ring digest. The claims stand in `Aggregate.RingForm.Statement` and the files below it. -/
namespace Aggregate.RingForm
theorem extracts : Outer.Extracts :=
  Proof.extracts_all
theorem extractsQuantum : Outer.ExtractsQuantum :=
  Proof.extracts_quantum
theorem extractsClosed : Outer.ExtractsClosed :=
  Proof.extracts_closed
theorem decodes : Decodes :=
  Proof.decodes
theorem headline : Headline :=
  Proof.headline
theorem headlineQuantum : HeadlineQuantum :=
  Proof.headlineQuantum
theorem onDemand : OnDemand :=
  Proof.onDemand
theorem weighted : Weighted :=
  Proof.weighted
theorem forces : Forces :=
  Proof.forces
theorem outside : Outside :=
  Proof.outside
theorem fidelity : Fidelity :=
  Proof.fidelity
theorem below : Below :=
  Proof.below
theorem joined : Joined :=
  Proof.joined
theorem events : Events :=
  Proof.events
theorem realTarget : RealTarget :=
  Proof.realTarget
theorem idealHash : IdealHash :=
  Proof.idealHash
theorem saltsOnRequest : OnRequest :=
  Proof.saltsOnRequest
theorem joinedOnDemand : JoinedOnDemand :=
  Proof.joinedOnDemand
theorem complete : Outer.Complete :=
  Proof.complete
theorem joinedQuantum : JoinedQuantum :=
  Proof.joinedQuantum
theorem chained : Chained :=
  Proof.chained
end Aggregate.RingForm
