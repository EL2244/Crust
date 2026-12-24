import QuorumLock.Proof.Opening.Programs
/-! # The bound on checks is reached -/
open scoped ENNReal Classical
namespace QuorumLock.Opening
open Shared.QueryTrees
open Common (Prog)

/-- **One call wins with probability `1 / |O|`.** One honest party has the input `false`, and the adversary calls `true`. -/
theorem one_call_wins (O : Type) [Fintype O] [Nonempty O] :
    secondKey (O := O) (fun _ : Unit => false) (fun _ => some ()) (fun _ => Common.call true) True =
      (Fintype.card O : ℝ≥0∞)⁻¹ := by
  rw [← Ex_ind_true]
  simp only [secondKey, bind, pure, Ex_bind, Ex_pure, Common.call, Common.lawWith]
  rw [← unif_eq, Ex_ufun_update true, Ex_comm]
  refine (Ex_congr _ fun G => ?_).trans (Ex_const _ _)
  rw [← Ex_unif_hit (G false)]
  exact Ex_congr _ fun a => by simp

end QuorumLock.Opening
