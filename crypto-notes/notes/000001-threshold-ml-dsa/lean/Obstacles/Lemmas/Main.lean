import Obstacles.Lemmas.Proof.Algebra
import Obstacles.Lemmas.Proof.Counting
/-! The short lemmas, each under the claim of the same name. -/
namespace Obstacles.Lemmas

theorem valve_hides : Valve := valve_holds
theorem product_form : ProductForm := productForm_holds
theorem secret_choice : SecretChoice := secretChoice_holds
theorem drop_silent : DropSilent := dropSilent_holds
theorem omitted_forces_forged : OmittedForcesForged := omittedForcesForged_holds
theorem erased_meets_quorum : ErasedMeetsQuorum := erasedMeetsQuorum_holds
theorem thresholds : Thresholds := thresholds_holds
theorem packing : Packing := packing_holds
theorem strong_needs_unique : StrongNeedsUnique := strongNeedsUnique_holds

end Obstacles.Lemmas
