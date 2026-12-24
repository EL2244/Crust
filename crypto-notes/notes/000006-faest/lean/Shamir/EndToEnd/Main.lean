import Shamir.EndToEnd.Compose
import Shamir.EndToEnd.Ctr
import Shamir.EndToEnd.HybridFinal
import Shamir.EndToEnd.Keys
import Shamir.EndToEnd.Batch
import Shamir.EndToEnd.Fixed
import Shamir.EndToEnd.Count
import Shamir.EndToEnd.Quantum
/-! The theorems of Spec/Composition.lean that do not depend on the protocol. -/
namespace Faest.Shamir.E2E

theorem steps : Steps := ⟨ctrStep, hybridStep, fun D M h => staticStep D M h (fixedStep D M h (batchStep D h)), countStep⟩

theorem composes : Composes := composes_of steps
theorem quantumComposes : QuantumComposes := quantumComposes_of steps
theorem resources : Resources := resources_of steps

end Faest.Shamir.E2E
