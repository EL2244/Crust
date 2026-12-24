import Refine.LargeEngine.Proof.Matrices.Apply
import Refine.LargeEngine.Proof.Matrices.Inverse
/-! # Matrices -/
namespace Refine.LargeEngine.Proof
open Aeneas.Std.WP
theorem onMatrices_holds : OnMatrices := fun B ρ _ => ⟨fun rows cols h h' => spec_mono (matrix_new rows cols h h') fun _ k => ⟨k.1 ρ, k.2⟩,
  fun m M hm => ⟨matrix_row m M hm, matrix_keep m M hm, fun x g hx hg => ⟨Apply.times_spec B hm x g hx hg,
    fun y h hy => Apply.apply_spec B hm x y g h hx hy hg⟩, inverse_spec B ρ hm⟩⟩
end Refine.LargeEngine.Proof
