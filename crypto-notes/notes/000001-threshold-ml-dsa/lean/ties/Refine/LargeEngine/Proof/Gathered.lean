import Refine.LargeEngine.Proof.Supply.Gather
namespace Refine.LargeEngine.Proof
open Supply
theorem gathered_holds : Gathered := ⟨fun B _ _ => parity_spec B, fun H _ _ => gather_spec H⟩
end Refine.LargeEngine.Proof
