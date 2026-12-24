import Gyre.Async.Proof.Arith.Base1
open Common.Coin

namespace Gyre.Async.Arith
variable {Q α β : Type} {R : Q → Type}

namespace Link

theorem leaf_bind_of {p : Prog Q R α} {f : α → Prog Q R β} {a : α} {b : β} (hp : Leaf p a) (hf : Leaf (f a) b) :
    Leaf (p >>= f) b := by
  induction hp with
  | ret a => exact hf
  | coin i _ ih => exact .coin i (ih hf)
  | ask r _ ih => exact .ask r (ih hf)
theorem leaf_unif {β : Type} [Fintype β] [Nonempty β] (b : β) : Leaf (unif β : Prog Q R β) b := by
  refine .coin (Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm b) ?_
  rw [Equiv.symm_apply_apply]; exact .ret b
end Link

end Gyre.Async.Arith
