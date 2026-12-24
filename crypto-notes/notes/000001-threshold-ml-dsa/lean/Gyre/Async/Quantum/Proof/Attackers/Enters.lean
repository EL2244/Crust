import Gyre.Async.Quantum.Proof.Attackers.Reach
import Gyre.Async.Quantum.Statement.Attackers
open Gyre.Async.Digests Common Quantum
noncomputable section
namespace Gyre.Async.Quantum
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]
omit [Fintype L] in
theorem Ideal.keeps_state (p : Game.Setup L) (H τ υ ς step) (x : Call₂ (V L)) (σ) (hx : Rule.oracle x) :
    (reply p H τ υ ς step x σ).2 = σ := by
  rcases x with (x | _ | _ | _) | _ | _
  · show (p.reply H τ υ ς step (.old (.hash (onPlace _ x))) σ).2 = σ
    generalize onPlace _ x = y
    cases y <;> rfl
  all_goals first | rfl | cases hx
theorem Ideal.enters : Ideal.Enters L := fun p H Ex S A F hF => by
  refine Hosted.enters (k := 0) ?_ A _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl <;>
  exact .coins _ fun _ => .coins _ fun _ => .coins _ fun _ => .coins _ fun _ => .coins _ fun _ => .coins _ fun _ =>
    .base _ _ _ _ (pointwise_pure _ (Ideal.keeps_state p H _ _ _ _))
theorem Real.enters : Real.Enters L := fun _ _ _ _ A => Hosted.enters (k := 0)
  (.coins _ fun _ => .coins _ fun _ => .coins _ fun _ => .coins _ fun _ => .coins _ fun _ => .coins _ fun _ =>
    .base _ _ _ _ (pointwise_pure _ fun x _ hx => by cases x <;> first | rfl | cases hx)) A _
end Gyre.Async.Quantum
