import Refine.LargeEngine.Proof.Chose.Choose
namespace Refine.LargeEngine.Proof
open Slices
theorem chose_holds : Chose := fun B _ _ ne _ j v hj =>
  ⟨fun _ _ _ _ _ _ _ _ _ => choose_spec B ne v j hj, fun runs _ _ _ _ => chosen_spec B v j hj runs⟩
end Refine.LargeEngine.Proof
