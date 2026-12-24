import Stateless.Steps.Proof.Realizes.Price
/-! # The count of calls of the oracles -/
noncomputable section
namespace Stateless.Steps.Ops
open Common

/-- **The count of calls**: one for a call of the forger, and at most 128 for a request. -/
theorem counted : Counted := by
  intro P Memo α F settle A H pk J p c n hc hn
  have := costs_play (a := 1) (u := 0) (k := 0) (δ := 0) F settle A H pk J (.inr hc) hn
  refine Pays.spent Op.answers (fun x r => ?_) (this.mono (by omega))
  rcases x with x | x <;> cases x <;> first | exact Nat.zero_le _ | exact (one_mul _).ge
end Stateless.Steps.Ops
