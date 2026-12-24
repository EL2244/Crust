import Common.Threshold.Refused.Main
import Common.Threshold.Refused.Proof.Recorded
import Common.Threshold.Proof.Idle
import Graupel.Main
import Graupel.Heeded.Statement.Claim
/-! # Graupel with refused commands: the condition, and the bounds from those on Graupel -/
noncomputable section
namespace Graupel.Heeded
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused.Proof
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {α : Type} {qH M q d h : ℕ}

theorem never : (scheme F T N).NeverReshares Output.refused := fun _ _ _ _ _ _ _ => rfl
theorem allows (w : Log (scheme F T N)) (i run x) (a : (model F T N).allows w i run x) :
    (model F T N).allows (w.heeded Output.refused) i run x := by
  exact ⟨(sum_add_le _ _).trans a.1, le_of_eq_of_le (congrArg Set.ncard
    (Set.ext fun _ => exists₄_congr fun _ _ _ _ => and_congr_left' started_add_sign)) a.2⟩
theorem foretoldAt (g : Config (scheme F T N)) : (model F T N).ForetoldAt (refusal F T N) g :=
  foretoldAt_of_never never g (allows _) fun _ => id
theorem foretold : (model F T N).Foretold (refusal F T N) C := fun g _ => foretoldAt g
theorem transfer (win : Goal (scheme F T N) α) (A) :
    success F T N C win A = (model F T N).adv (.random Oracle.dist) C win (behind F T N C A) :=
  Threshold.Refused.exact _ _ _ _ _ _ (refusal F T N) C foretold _ win A
theorem finished_heeded (w : Log (scheme F T N)) : Finished F T N (w.heeded Output.refused) = Finished F T N w := by
  funext y c r
  exact propext (and_congr_right' (exists₃_congr fun _ _ _ => and_congr started_sign (and_congr
    (iff_of_eq (congrFun (congrFun (congrFun noted_heeded _) _) _)) (and_congr mem_message mem_message))))
/-- The corrupt machines are those of C, and no step notes a key. -/
def Static (C : Finset Party) (g : Config (scheme F T N)) : Prop :=
  (∀ j, g.log.Corrupt j ↔ j ∈ C) ∧ Witness.Idle.NotesMeet (fun n => ∀ k, Note.key k ∉ n) g
theorem keyless (i run x c s) : Leaves (fun r => ∀ k, Note.key k ∉ r.1.2) ((scheme F T N).step i run x c s) := by
  have via {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} {P : β → Prop} (p : Prog Q R β) (v : (x : Q) → Prog Q' R' (R x))
      (u : Leaves P p) : Leaves P (p.via v) := by
    induction p with
    | ret a => exact u
    | draw l k ih => exact fun b => ih b (u b)
    | ask x k ih => exact Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun r _ => ih r (u r)
  refine via _ _ ?_
  cases input s.secrets x with
  | none => exact fun _ => List.not_mem_nil
  | some y => exact Leaves.map _ (Leaves.of_forall (fun y k => by cases y.1 <;> simp [notes]) _)
theorem static_play (A : Threshold.Adversary (scheme F T N) α) : Leaves (fun r => Static C r.2) ((model F T N).play C A) := by
  refine leaves_play (Leaves.of_forall (fun d => ⟨fun j => by simp [Log.Corrupt], fun i r x o n m => by simp at m⟩) _)
    (fun x g u => Leaves.and ?_ (Witness.Idle.notesMeet_answer _ _ keyless x g u.2)) A
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact fun _ => u.1
  · rw [answer_step]
    split_ifs
    · intro v
      show Leaves _ (g.step i run x v >>= _)
      exact Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun r _ j => corrupt_add_step.trans (u.1 j)
    · exact u.1
  · rw [Model.answer, if_neg fun c => c.1]; exact u.1
  · exact x.elim
theorem stricter (moment) (A : Adversary F T N) : Graupel.forge F T N moment C A ≤ forge F T N C moment A := by
  refine forged_le (M := model F T N) (no := Output.refused) (P := Unsigned F T N moment) 4 (fun w f u => ?_) _ C A
  cases moment
  · exact fun y => (congrFun released_heeded y).symm ▸ new_heeded (u y)
  · exact fun y => (congrFun (finished_heeded w) y).symm ▸ new_heeded (u y)
theorem noLoss : NoLoss := fun E F T N C => by
  refine ⟨never, foretold, fun _ => transfer, fun α A => ?_, stricter⟩
  · refine (((Threshold.Refused.plain _ _ α _ _ (model F T N) _ C never).2 A).and (static_play A)).mono
      fun r ⟨a, b, c⟩ strict h => ⟨((a strict h).2 fun _ _ t => t).trans ?_, (a strict h).1⟩
    have born : r.2.log.Born h ↔ h = ⟨r.2.log.pub.pk, committee T N⟩ :=
      ⟨fun u => u.resolve_right fun ⟨_, _, i, _, run, _, _, x, o, n, m, k⟩ => c _ _ _ _ _ m _ k, .inl⟩
    rw [born]
    refine and_congr_right fun e => ?_
    subst e
    refine Iff.of_eq (congrArg (fun s : Finset Party => #s < T) ?_)
    ext j
    simp only [mem_filter, committee, mem_univ, true_and, Model.Honest, Log.Party, scheme, model, false_and,
      not_false_eq_true, and_true, exists_eq, exists_eq_left, not_not]
    exact and_comm.trans (and_congr_left' (b j))

theorem bounded {A : Adversary F T N} (b : Bounded F T N A qH M) : Bounded F T N (behind F T N C A) qH M :=
  fun x => ⟨run_law (b x).1, run_law (b x).2⟩
theorem unforgeable_holds : Unforgeable := fun E F T N C ε A qH M a b c e r u =>
  (transfer _ A).trans_le (Graupel.unforgeable E F T N C ε _ qH M a b c e r (bounded u))
theorem atLastMessage_holds : UnforgeableAtLastMessage := fun E F T N C ε A qH M a b c e r u =>
  (transfer _ A).trans_le (Graupel.unforgeable_at_last_message E F T N C ε _ qH M a b c e r (bounded u))
theorem with_holds {x y} (h : Graupel.UnforgeableWith x y) : UnforgeableWith x y := fun m E F T N C ε A qH M a b c e r u =>
  (transfer _ A).trans_le (h m E F T N C ε _ qH M a b c e r (bounded u))
theorem oneMore_holds : OneMoreUnforgeable := fun E F T N C ε A qH M n a b c e r u =>
  (transfer _ A).trans_le (Graupel.one_more_unforgeable E F T N C ε _ qH M n a b c e r fun x =>
    ⟨run_law (u x).1, run_law (u x).2.1, run_leaves (u x).2.2⟩)
theorem strong_holds : StronglyUnforgeableAtLastMessage := fun E F T N C ε A qH M a b c e r u =>
  (transfer _ A).trans_le (Graupel.strongly_unforgeable_at_last_message E F T N C ε _ qH M a b c e r fun x =>
    ⟨run_law (u x).1, run_law (u x).2⟩)
section
variable {B : Quantum.Attacker (Given E) (Move (scheme F T N)) Move.Reply α}
theorem quantum_transfer (u : B.Caps Move.isOracle 1 q d h) (win : Goal (scheme F T N) α) :
    success F T N C win B.shadow = (model F T N).adv (.random Oracle.dist) C win (quantumBehind F T N C B).shadow :=
  exact_inside (M := model F T N) (R := refusal F T N) foretold u _ win
theorem caps_behind (u : B.Caps Move.isOracle 1 q d h) : (quantumBehind F T N C B).Caps Move.isOracle 1 q d h :=
  inside_caps (M := model F T N) (R := refusal F T N) u
theorem alike_behind (u : B.Caps Move.isOracle 1 q d h) (x) :
    Alike (behind F T N C B.shadow x) ((quantumBehind F T N C B).shadow x) := inside_alike (M := model F T N) (R := refusal F T N) u x
theorem sends_behind (u : B.Caps Move.isOracle 1 q d h) {x} (m : Law.Calls (!Move.isOracle ·) (B.shadow x) M) :
    Law.Calls (!Move.isOracle ·) ((quantumBehind F T N C B).shadow x) M := inside_calls (M := model F T N) (R := refusal F T N) u m
theorem leaves_behind (u : B.Caps Move.isOracle 1 q d h) {P} (l : ∀ x, Leaves P (B.shadow x)) (x) :
    Leaves P ((quantumBehind F T N C B).shadow x) := inside_leaves (M := model F T N) (R := refusal F T N) u l x
end
theorem quantum_holds : QuantumUnforgeable := fun E F T N C ε B q d h M a b c e r u m =>
  (quantum_transfer u _).trans_le (Graupel.quantum_unforgeable E F T N C ε (quantumBehind F T N C B) q d h M a b c e r
    (caps_behind u) fun x => sends_behind u (m x))
theorem quantumAtLastMessage_holds : QuantumUnforgeableAtLastMessage := fun E F T N C ε B q d h M a b c e r u m =>
  (quantum_transfer u _).trans_le (Graupel.quantum_unforgeable_at_last_message E F T N C ε (quantumBehind F T N C B) q d h M
    a b c e r (caps_behind u) fun x => sends_behind u (m x))
theorem quantumWith_holds {x y} (k : Graupel.QuantumUnforgeableWith x y) : QuantumUnforgeableWith x y :=
  fun mo E F T N C ε B q d h M a b c e r u m =>
  (quantum_transfer u _).trans_le (k mo E F T N C ε (quantumBehind F T N C B) q d h M a b c e r (caps_behind u)
    fun x => sends_behind u (m x))
theorem quantumOneMore_holds : QuantumOneMoreUnforgeable := fun E F T N C ε B q d h M n a b c e r u m =>
  (quantum_transfer u _).trans_le (Graupel.quantum_one_more_unforgeable E F T N C ε (quantumBehind F T N C B) q d h M n
    a b c e r (caps_behind u) fun x => ⟨sends_behind u (m x).1, leaves_behind u (fun x => (m x).2) x⟩)
theorem quantumStrong_holds : QuantumStronglyUnforgeableAtLastMessage := fun E F T N C ε B q d h M a b c e r u m =>
  (quantum_transfer u _).trans_le (Graupel.quantum_strongly_unforgeable_at_last_message E F T N C ε
    (quantumBehind F T N C B) q d h M a b c e r (caps_behind u) fun x => sends_behind u (m x))
theorem fromStandard_holds : FromStandard :=
  ⟨with_holds from_lattices, fun n pre S a b => with_holds (from_stock n pre S a b), with_holds from_lwe,
    with_holds from_lwe_and_lattices, quantumWith_holds quantum_from_lattices, quantumWith_holds quantum_from_lwe_and_lattices⟩
theorem oneMoreWith {x y} (k : OneMore.UnforgeableWith x y) : OneMoreWith x y := fun E F T N C ε A qH M n a b c e r u =>
  (transfer _ A).trans_le (k E F T N C ε (behind F T N C A) qH M n a b c e r fun x =>
    ⟨run_law (u x).1, run_law (u x).2.1, run_leaves (u x).2.2⟩)
theorem oneMoreFromStandard : OneMoreFromStandard := fun x hx =>
  ⟨fun y hy => ⟨oneMoreWith ((one_more_from_standard x hx).1 y hy).1, fun E F T N C ε B q d h M n a b c e r u m =>
    (quantum_transfer u _).trans_le (((one_more_from_standard x hx).1 y hy).2 E F T N C ε (quantumBehind F T N C B) q d h M n
      a b c e r (caps_behind u) fun x => ⟨sends_behind u (m x).1, leaves_behind u (fun x => (m x).2) x⟩)⟩,
    fun n pre S a b => oneMoreWith ((one_more_from_standard x hx).2 n pre S a b)⟩
theorem strongWith {x y} (k : Marked.UnforgeableWith x y) : StrongWith x y := fun E F T N C ε A qH M a b c e r u =>
  (transfer _ A).trans_le (k E F T N C ε (behind F T N C A) qH M a b c e r fun x => ⟨run_law (u x).1, run_law (u x).2⟩)
theorem strongFromStandard : StrongFromStandard := fun x hx =>
  ⟨fun y hy => ⟨strongWith ((strong_from_standard x hx).1 y hy).1, fun E F T N C ε B q d h M a b c e r u m =>
    (quantum_transfer u _).trans_le (((strong_from_standard x hx).1 y hy).2 E F T N C ε (quantumBehind F T N C B) q d h M
      a b c e r (caps_behind u) fun x => sends_behind u (m x))⟩,
    fun n pre S a b => strongWith ((strong_from_standard x hx).2 n pre S a b)⟩
end Graupel.Heeded
