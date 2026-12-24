import Graupel.Adaptive.Quantum.Refused.Statement
import Graupel.Adaptive.Quantum.Strong
import Graupel.Adaptive.Refused.Proof
/-! # Proofs for the strong forms under adaptive corruption with refused commands -/
noncomputable section
namespace Graupel.Adaptive.Strong.Refused
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused.Proof Graupel.Falls
open Graupel.Adaptive.Refused (refusal foretoldAt finished_heeded)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {α : Type} {M q d h : ℕ}
def hashed (g : Config (scheme F T N)) (l : List Release.Entry) : List Mark :=
  l.map fun e => (e, hashAt (g.state e.1).1 e.2.1 e.2.2.1.attempt)
theorem quiet : Quiet fun g x r => hashed g (entries F T N g x r) :=
  ⟨fun g w x r => congrArg (hashed g) (Adaptive.Refused.quiet.log g w x r),
    fun g i run x => congrArg (hashed g) (Adaptive.Refused.quiet.step g i run x), fun _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
theorem transfer (win) (A : Threshold.Adversary (scheme F T N) α) :
    success F T N win A = Strong.success F T N win ((sieve F T N).run A) := by
  refine Prog.Same.pr (.right _ fun d => ?_) _
  have := recorded (M := model F T N) (R := refusal F T N) (C := ∅) (I := fun _ => True)
    (fun _ _ _ => Leaves.of_forall (fun _ => trivial) _) (fun g _ => foretoldAt g) quiet win A
    (d.1, fun _ => none) d.2.1 d.2.2 trivial
  simp only [toList_empty, List.map_nil] at this
  exact this
section
variable (w : Log (scheme F T N))
theorem enough_eq : (model F T N).Enough (w.heeded Output.refused) = (model F T N).Enough w := enough_heeded
theorem honest_eq : (model F T N).Honest (w.heeded Output.refused) = (model F T N).Honest w := honest_heeded
theorem released_eq (l) : Released F T N l (w.heeded Output.refused) = Released F T N l w := by
  funext y z c r
  unfold Released
  rw [finished_heeded]
  exact propext (and_congr_right' (exists_congr fun _ => and_congr_left' started_sign))
theorem releasedOn_eq : ReleasedOn F T N (w.heeded Output.refused) = ReleasedOn F T N w := by
  funext l r o a z
  unfold ReleasedOn
  rw [enough_eq, honest_eq, released_eq]
theorem requestOf_eq : requestOf F T N (w.heeded Output.refused) = requestOf F T N w := by
  funext c run
  refine findSome_heeded fun e r => ?_
  rcases e with ⟨i, run, (_ | _ | _ | _ | _) | _, o, n⟩ | i <;> first | rfl | exact r.elim
theorem bodiesOf_eq : bodiesOf F T N (w.heeded Output.refused) = bodiesOf F T N w := by
  funext c rid
  refine congrArg₂ Option.bind (findSome_heeded fun e r => ?_) (funext fun _ => findSome_heeded fun e r => ?_)
  · rcases e with ⟨i, run, (_ | _ | _ | _ | _) | _, o, n⟩ | i
    case step.inl.reshare => obtain ⟨rfl, -⟩ := r; rfl
    all_goals exact r.elim
  · rcases e with ⟨i, run, (_ | _ | _ | _ | _) | _, o, n⟩ | i <;> first | rfl | exact r.elim
theorem picked_eq : picked F T N (w.heeded Output.refused) = picked F T N w := by
  funext l h m
  unfold picked
  rw [requestOf_eq, bodiesOf_eq, releasedOn_eq, honest_eq]
  refine congrArg (Prog.via _) (congrArg (_ >>= ·) (funext fun μ => mapM_heeded fun e r => ?_))
  rcases e with ⟨i, run, (_ | _ | _ | _ | _) | _, o, n⟩ | i <;> first | rfl | exact r.elim
theorem excused_eq : Excused F T N (w.heeded Output.refused) = Excused F T N w := by
  funext l h m ct
  unfold Excused
  rw [releasedOn_eq, honest_eq]
  exact propext (exists₄_congr fun _ _ _ _ => and_congr_right' <| and_congr_right' <| and_congr_right' <|
    exists₃_congr fun _ _ _ => and_congr_right' (and_congr_left' started_sign))
end
theorem transfers_hold : Transfers := fun E F T N => by
  refine ⟨fun _ => transfer, fun A => Prog.Le.pr _ (Prog.Le.bind fun _ => Prog.Le.bind fun ⟨⟨h, m, L⟩, g, l⟩ => ?_),
    fun A => Prog.Le.pr _ (Prog.Le.bind fun _ => Prog.Le.bind fun ⟨⟨f, s⟩, g, l⟩ => ?_)⟩
  · simp only [Goal.heeded, pointGoal, picked_eq]
    exact Prog.Le.bind fun _ => Prog.Le.bind fun _ => Prog.Le.ret fun ⟨a, b⟩ => ⟨protects_heeded a, b⟩
  · simp only [Goal.heeded, hashGoal, excused_eq, Model.valid, LawfulMonad.bind_assoc, pure_bind]
    exact Prog.Le.bind fun _ => Prog.Le.bind fun _ => Prog.Le.ret fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, protects_heeded b⟩, c⟩
theorem proj (P : α × Config (scheme F T N) → Prop) (p : Prog (Move (scheme F T N)) Move.Reply α) (g l)
    (h : Leaves P (p.serve (model F T N).answer g)) : Leaves (fun r => P (r.1, r.2.1)) (p.serve (Strong.answer F T N) (g, l)) := by
  induction p generalizing g l with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b _ _ (h b)
  | ask x k ih =>
    have h' : Leaves P ((model F T N).answer x g >>= fun r => (k r.1).serve (model F T N).answer r.2) := h
    show Leaves _ (Strong.answer F T N x (g, l) >>= fun r => (k r.1).serve (Strong.answer F T N) r.2)
    rw [Strong.answer, bind_map_left]
    exact Leaves.bind (leaves_of_bind h') fun r u => ih _ _ _ u
theorem noLoss : NoLoss := fun E F T N α A => by
  have both := ((Adaptive.Refused.noLoss E F T N).2.2
    (fun y => (fun _ => (⟨⟨y.1.pk, committee T N⟩, [], ⟨[], 0, fun _ => false⟩⟩ : Forgery types)) <$> A y)).2.2
  unfold Model.play at both
  refine Leaves.bind (leaves_of_bind both) fun d u => ?_
  simp only [toList_empty, List.map_nil, Finset.notMem_empty, if_false] at u
  rw [serve_map, map_eq_pure_bind] at u
  exact (proj _ _ _ [] (leaves_of_bind u)).mono fun r v strict h => ⟨(v strict h).1, (v strict h).2.2⟩
variable {B : Player F T N α}
theorem caps (u : B.Caps Move.isOracle 1 q d h) : (quantumBehind F T N B).Caps Move.isOracle 1 q d h :=
  inside_caps (M := model F T N) (R := refusal F T N) u
theorem sends (u : B.Caps Move.isOracle 1 q d h) {x} (m : Law.Calls (!Move.isOracle ·) (B.shadow x) M) :
    Law.Calls (!Move.isOracle ·) ((quantumBehind F T N B).shadow x) M := inside_calls (M := model F T N) (R := refusal F T N) u m
theorem alike (u : B.Caps Move.isOracle 1 q d h) (x) : Alike ((sieve F T N).run B.shadow x) ((quantumBehind F T N B).shadow x) :=
  inside_alike (M := model F T N) (R := refusal F T N) u x
theorem quantum_transfer (u : B.Caps Move.isOracle 1 q d h) (win) :
    success F T N win B.shadow = Strong.success F T N win (quantumBehind F T N B).shadow :=
  (transfer win _).trans (Prog.Same.pr (.right _ fun _ => .left (.serve (.of_alike (alike u _)) _ _) _) _)
theorem kept_holds : Kept := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u m => ⟨caps u, fun x => sends u (m x), quantum_transfer u⟩
theorem byPoints : ByPoints := fun E F T N B ε q d h M a b c e r u m n l =>
  (quantum_transfer u _).trans_le (by_points E F T N (quantumBehind F T N B) ε q d h M a b c e r (caps u) (fun x => sends u (m x)) n
    (inside_leaves (M := model F T N) (R := refusal F T N) u l))
theorem byHashes : ByHashes := fun E F T N B ε q d h M a b c e r u m =>
  (quantum_transfer u _).trans_le (by_hashes E F T N (quantumBehind F T N B) ε q d h M a b c e r (caps u) fun x => sends u (m x))
end Graupel.Adaptive.Strong.Refused
