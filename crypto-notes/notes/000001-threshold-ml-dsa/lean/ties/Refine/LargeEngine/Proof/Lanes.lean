import Refine.LargeEngine.Statement.Base
import Refine.LargeEngine.Proof.Lanes.Scalars
/-! # The readings lose nothing -/
namespace Refine.LargeEngine.Proof
theorem faithful_holds : Faithful := ⟨fun _ _ _ => IsData.unique,
  fun _ a b _ h h' => Aeneas.Std.Array.ext _ _ (IsRow.unique h h' (by simp)), fun _ _ _ _ => IsMat.unique⟩
end Refine.LargeEngine.Proof
