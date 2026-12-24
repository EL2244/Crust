import Cost.Statement.ShortKeys
import Cost.Proof.KeyOnly
import Cost.Proof.Quantum.Below
/-! # One signer, around a quantum forger -/
namespace Cost.Short
open Common ShortLived Cost.Ladder
theorem lifts_of (h : Superposed.Row) : Lifts := fun O S _ α' _ _ M A T j q d k i g hA hM => by
  have H := h (Rho × Mat) (Move S.X S.Off) (Bytes × List Sig) Instance O.Q α' Move.Reply O.R O.library M Move.isHash (fun _ => true) 1 i A j q d k hA
    (pointwise_wider hM.2)
  refine ⟨H.1, ?_, Superposed.unrolls_below hA hM.2 hM.1 (size_instance i) g⟩
  have := H.2 O.ρ _ _ T _ hM.1 (size_instance i) (fun _ => true) O.g g fun z _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rwa [one_mul] at this
end Cost.Short
