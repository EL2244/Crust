import Faest.QProof.Run
import Faest.Spec.QStatement
namespace Faest
theorem qProbRange : QProbRange := fun _ _ p => ⟨probQROM_nonneg p, probQROM_le_one p⟩
end Faest
