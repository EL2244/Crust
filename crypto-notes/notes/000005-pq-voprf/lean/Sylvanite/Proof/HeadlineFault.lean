import Sylvanite.Proof.Impl.Fault
import Sylvanite.Proof.Impl.SumChecked
import Sylvanite.Proof.Impl.SumValue
import Sylvanite.Proof.Impl.SumComplete
/-! Faults in a loaded key, for every hash function. The classes are stated in Spec/Code/FaultDefs.lean and Spec/Code/SumDefs.lean. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Headline
open Impl Impl.Api

set_option maxRecDepth 8000 in
open Sum in
theorem sums : Sums ∧ Examples := by
  refine ⟨⟨?_, ?_⟩, examples⟩
  · exact checked_of total same_eq server_value server_complete
  · exact checked_of total same_eq evaluator_value evaluator_complete

theorem latch : Fault.OneNumber ∧ Fault.Replayed ∧ Fault.Price := ⟨Fault.oneNumber, Fault.replayed, Fault.price⟩

end Sylvanite.Headline
