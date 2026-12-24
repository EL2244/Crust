import Aggregate.Registered.Proof.Bounds
import Aggregate.Registered.Proof.Complete
/-! The theorems on flat Moraine on registered keys. Each claim stands in `Aggregate.Registered.Statement`. -/
namespace Aggregate.Registered
theorem decoded : Decoded := Proof.decoded
theorem members : Members := Proof.members
theorem covers : Covers := Proof.covers
theorem absent : Absent := Proof.absent
theorem complete : Complete := Proof.complete
theorem extracts : Extracts three ∧ Extracts one := Proof.extracts
theorem classical : Bounds three ∧ Bounds one := Proof.classical
theorem onDemand : OnDemand three ∧ OnDemand one := Proof.onDemand
theorem quantumThree [Fintype (system three).In] [AddCommGroup (system three).Out] : QuantumBounds three :=
  Proof.quantumThree
theorem quantumOne [Fintype (system one).In] [AddCommGroup (system one).Out] : QuantumBounds one := Proof.quantumOne
end Aggregate.Registered
