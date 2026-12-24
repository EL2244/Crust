import Refine.MoulinMajorityFull.Proof.BatchCoordinator
import Refine.MoulinMajorityFull.Proof.CoordinatorAll
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeBatch
import Refine.MoulinMajorityFull.Proof.CoordinatorCodedAll
namespace Refine.MoulinMajorityFull.Coordinator
theorem codeRefs : CodeRefs := codeRefs_of courses fun X K laws => replays X laws K
theorem codedOnCode : CodedOnCode := coded_of codeRefs
theorem carriedOnCode : CarriedOnCode := fun G k X j₀ ok hw hv held =>
  carries_holds G k X.toTables _ _ ok (fun _ _ u ⟨z, m, b⟩ => ⟨z, u m, b⟩) (codedOnCode G k X j₀ ok hw hv held)
end Refine.MoulinMajorityFull.Coordinator
