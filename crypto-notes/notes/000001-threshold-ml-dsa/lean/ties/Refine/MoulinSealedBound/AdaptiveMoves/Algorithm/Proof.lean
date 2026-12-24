import Refine.MoulinSealedBound.AdaptiveMoves.Algorithm.Statement
import Refine.MoulinSealedBound.AdaptiveMoves.Proof.Bounds
/-! # The attacker on the code keeps its counts on bytes -/
namespace Refine.MoulinSealedBound.AdaptiveMoves
open Common MoulinMajority.Adaptive MoulinMajority.Adaptive.Sealed.OnBytes.Moves
theorem raised_sends {G : Setup} {α : Type} {T K} {A : Foe G α} {q d h N} (u : A.Caps Call.isOra 1 q d h) (s : Sends Call.isOra A.shadow N) :
    Sends Threshold.Move.isOracle (raised T K A).shadow N := fun y => ((raised_alike u y).calls_iff _).1 (by
  rw [lifted_eq]; exact passed_calls _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ _ (s _))
theorem forgerIn_of (b : Making.ForgerInBound) : ForgerInBound := fun G T K κ _ q d h N hG s c => b G T K κ _ q d h N hG (raised_sends c s) (raised_caps c)
theorem signerIn_of (b : Making.SignerInBound) : SignerInBound := fun G T K κ pre _ q d h N hG s c => b G T K κ pre _ q d h N hG (raised_sends c s) (raised_caps c)
end Refine.MoulinSealedBound.AdaptiveMoves
