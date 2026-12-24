import Aggregate.Built.Proof.OnRequest
import Aggregate.Built.Proof.QuantumReads
import Aggregate.Built.Proof.Fills
import Aggregate.Built.Proof.Inner
import Aggregate.Built.Proof.OnDemand
import Aggregate.Built.Proof.Target
/-! The theorems on the built two-layer Moraine. The claims stand in `Aggregate.Built.Statement` and the files below it. -/
namespace Aggregate.Built
theorem headline : Headline :=
  Proof.headline
theorem headlineQuantum : HeadlineQuantum :=
  Proof.headlineQuantum
theorem onDemand : OnDemand :=
  Proof.onDemand
theorem fidelity : Fidelity :=
  Proof.fidelity
theorem below : Below :=
  Proof.below
theorem events : Events :=
  Proof.events
theorem idealHash : IdealHash :=
  Proof.idealHash
theorem joined : Joined :=
  Proof.joined
theorem weighted : Weighted :=
  Proof.weighted
theorem realTarget : RealTarget :=
  Proof.realTarget
theorem fills : Fills :=
  Proof.fills
theorem fillable : Fillable :=
  Proof.fillable
theorem joinedQuantum : JoinedQuantum :=
  Proof.joinedQuantum
theorem roots : Roots :=
  Proof.roots
theorem chained : Chained :=
  Proof.chained
theorem saltsOnRequest : OnRequest :=
  Proof.onRequest
theorem joinedOnDemand : JoinedOnDemand :=
  Proof.joinedOnDemand
theorem threshold : Threshold :=
  Proof.threshold
theorem setOnDemand : SetOnDemand :=
  Proof.setOnDemand
theorem thresholdReads : ThresholdReads :=
  Proof.thresholdReads
theorem setReads : SetReads :=
  Proof.setReads
end Aggregate.Built
