import Refine.LargeEngine.Proof.CheckPower
import Refine.LargeEngine.Proof.CheckFields
/-! # The four instances -/
namespace Refine.LargeEngine

theorem checkLawful_holds : CheckLawful := fun h => ⟨checkBit_laws h, checkSmall_laws h, checkWide_laws h, checkQ_laws h⟩

end Refine.LargeEngine
