import Refine.LargeEngine.Proof.Unwedged.Take
namespace Refine.LargeEngine.Proof
theorem unwedged_holds : Unwedged := fun B _ _ ne t κ j words _ _ => Wedge.take_spec B ne t κ j words
end Refine.LargeEngine.Proof
