import Graupel.Statement.Strong.Release.Points
import Graupel.Tamper.Refused.Follows
import Common.Threshold.Refused.Proof.Order
/-! # The goal by points on the voided log, and lists behind the swap -/
noncomputable section
namespace Graupel.Tamper.Refused.Deaf
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused
open Graupel.Release.Marks
section
variable {τ : Types} {O Q I α γ : Type} {RO : O → Type} {R : Q → Type} {S : Scheme τ O RO} {w : Log S} {pass : (x : Q) → Prog Q R (R x)}
theorem findSome_voided {f : Event S → Option γ} (u : ∀ i r x o n, f (.step i r (voided x) o n) = f (.step i r x o n)) :
    w.voided.events.findSome? f = w.events.findSome? f :=
  List.findSome?_map.trans (congrArg (List.findSome? · _) (funext fun e => by cases e; exacts [u .., rfl]))
theorem mapM_voided {f : Event S → Prog Q R γ} (u : ∀ i r x o n, f (.step i r (voided x) o n) = f (.step i r x o n)) :
    w.voided.events.mapM f = w.events.mapM f :=
  List.mapM_map.trans (congrArg (List.mapM · _) (funext fun e => by cases e; exacts [u .., rfl]))
theorem leaves_swapBy {A : I → Prog Q R α} {P y} (u : Leaves P (A y)) : Leaves P ((swapBy pass).run A y) := by
  rw [swapBy_run]
  exact Hop.leaves_bind (Proof.leaves_serve u _ _) fun _ a => a
theorem leaves_inside {B : Quantum.Attacker I Q R α} {P y} (u : Leaves P (B.shadow y)) : Leaves P ((B.inside (swapBy pass)).shadow y) :=
  Proof.leaves_tree (fun x (_ : Unit) => (·, ()) <$> pass x) u _
end
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (w : Log (scheme F T N))
theorem requestOf_voided : requestOf F T N w.voided = requestOf F T N w := by
  funext c run
  exact findSome_voided fun i r x o n => by rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
theorem bodiesOf_voided : bodiesOf F T N w.voided = bodiesOf F T N w := by
  funext c rid
  refine congrArg₂ Option.bind (findSome_voided fun i r x o n => ?_) (funext fun _ => findSome_voided fun i r x o n => ?_)
  · cases o <;> rfl
  · rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
theorem picked_voided (l) : picked F T N l w.voided = picked F T N l w := by
  funext h m
  have a : ReleasedOn F T N l w.voided = ReleasedOn F T N l w := by
    funext r o a
    unfold ReleasedOn
    rw [Proof.enough_voided, Proof.honest_voided, released_voided]
  unfold picked points
  rw [requestOf_voided, bodiesOf_voided, a, Proof.honest_voided]
  refine congrArg (Prog.via _) (congrArg (_ >>= ·) (funext fun μ => congrArg _ (mapM_voided fun i r x o n => ?_)))
  rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
theorem point_le (l f) (g : Config (scheme F T N)) : (pointGoal F T N l f g).Le ((pointGoal F T N l).voided f g) := by
  obtain ⟨h, m, L⟩ := f
  simp only [Goal.voided, pointGoal, picked_voided]
  exact Prog.Le.bind fun _ => Prog.Le.bind fun _ => Prog.Le.ret fun ⟨a, b⟩ => ⟨Proof.protects_voided a, b⟩
end Graupel.Tamper.Refused.Deaf
