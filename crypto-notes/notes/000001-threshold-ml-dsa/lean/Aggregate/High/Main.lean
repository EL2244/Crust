import Aggregate.High.Proof.Bounds
import Aggregate.High.Proof.CircuitAll
import Aggregate.High.Proof.Complete
import Aggregate.High.Proof.Headline
import Aggregate.High.Proof.Outer
/-! The theorems on two-layer Moraine near category 3. The claims stand in `Aggregate.High.Statement` and the files below it. -/
namespace Aggregate.High
theorem decoded : Decoded :=
  Proof.decoded
theorem extracts : Extracts :=
  Proof.extracts
theorem digestDecodes : Decodes :=
  Proof.digestDecodes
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
theorem joined : Joined :=
  Proof.joined
theorem events : Events :=
  Proof.events
theorem realTarget : RealTarget :=
  Proof.realTarget
theorem idealHash : IdealHash :=
  Proof.idealHash
theorem complete : Complete :=
  Proof.complete
theorem joinedQuantum : JoinedQuantum :=
  Proof.joinedQuantum
theorem joinedOnDemand : JoinedOnDemand :=
  Proof.joinedOnDemand
theorem threeCases : Below :=
  Proof.threeCases
theorem chained : Chained :=
  Proof.chained
end Aggregate.High
