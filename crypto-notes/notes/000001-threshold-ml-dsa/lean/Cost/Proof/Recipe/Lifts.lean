import Cost.Proof.Recipe.Top
import Cost.Proof.Quantum.Below
/-! # The recipe around a quantum forger -/
namespace Cost.Ladder
open Common Common.KeyOnly
theorem lifts_of (h : Superposed.Row) : RecipeLifts := fun O F _ α' _ _ M B A n T j q d k i g hA hM => by
  have H := h Unit (Bytes ⊕ F.Call) (Bytes × Sig) Instance O.Q α' (Replies F) O.R O.library M Sum.isLeft (fun _ => true) 1 i A j q d k hA
    (pointwise_wider hM.2)
  refine ⟨H.1, ?_, Superposed.unrolls_below hA hM.2 hM.1 (size_instance i) g⟩
  have := H.2 O.ρ _ _ T _ hM.1 (size_instance i) (fun _ => true) O.g g fun z _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rwa [one_mul] at this
end Cost.Ladder
