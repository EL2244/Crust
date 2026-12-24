import Stateless.Steps.Statement.Adder
/-! # The counter in the stateless signer's adder

The test whether a node needs its bit `P` is a recursion on a bound on the depth of a plan. On the four plans the bound is not reached. -/
namespace Stateless.Counters
open _root_.Stateless.Steps

/-- If one more level changes no answer at the nodes, then it changes no answer at the next bound either. -/
theorem needs_step (P : Plan) (d : ℕ) (h : ∀ i < P.nodes.length, P.needsP (d + 1) (P.digits.length + i) = P.needsP d (P.digits.length + i)) (c : ℕ) :
    P.needsP (d + 2) c = P.needsP (d + 1) c := by
  rw [Plan.needsP, Plan.needsP, Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  refine exists_congr fun nd => and_congr_right fun m => ?_
  rw [h nd.2 (List.snd_lt_of_mem_zipIdx m)]
/-- On the four plans, each bound on the depth from the number of nodes on gives the same answers. -/
theorem needs_same (k : Kind) (plan : Bool) (d c : ℕ) :
    (planOf k plan).needsP ((planOf k plan).nodes.length + d) c = (planOf k plan).needsP (planOf k plan).nodes.length c := by
  have base : ∀ i < (planOf k plan).nodes.length, (planOf k plan).needsP ((planOf k plan).nodes.length - 1 + 1) ((planOf k plan).digits.length + i) =
      (planOf k plan).needsP ((planOf k plan).nodes.length - 1) ((planOf k plan).digits.length + i) := by
    cases k <;> cases plan <;> decide
  have pos : (planOf k plan).nodes.length - 1 + 1 = (planOf k plan).nodes.length := by cases k <;> cases plan <;> rfl
  generalize planOf k plan = P at base pos ⊢
  generalize P.nodes.length - 1 = n at base pos
  have all : ∀ d c, P.needsP (n + d + 2) c = P.needsP (n + d + 1) c := fun d => by
    induction d with
    | zero => exact needs_step P n base
    | succ d ih => exact needs_step P (n + d + 1) fun i _ => ih _
  rw [← pos]
  induction d with
  | zero => rfl
  | succ d ih => rw [← ih, show n + 1 + (d + 1) = n + d + 2 by omega, all, show n + d + 1 = n + 1 + d by omega]
end Stateless.Counters
