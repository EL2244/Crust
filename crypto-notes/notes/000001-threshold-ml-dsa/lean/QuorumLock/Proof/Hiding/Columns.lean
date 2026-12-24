import QuorumLock.Proof.Hiding.Kernel
/-! # Enough columns fix the polynomials -/
open Polynomial
namespace QuorumLock

theorem columns_open_core : ColumnsOpen := fun P S Φ Φ' hS h => by
  classical
  funext k l
  refine injective_ofFn (P.f + 1) (sub_eq_zero.1 ?_)
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (S.image P.x) (fun y hy => ?_) ?_
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
    rw [eval_sub, eval_ofFn, eval_ofFn, h k c hc l, sub_self]
  · rw [Finset.card_image_of_injective _ P.x_inj, ← map_sub]
    exact (ofFn_natDegree_lt (Nat.succ_pos _) _).trans_le hS

end QuorumLock
