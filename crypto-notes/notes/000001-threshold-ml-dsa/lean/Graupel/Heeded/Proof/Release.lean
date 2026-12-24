import Graupel.Heeded.Proof.Claim
import Graupel.Heeded.Statement.Release
import Graupel.Release.Main
import Graupel.Release.Strong.Main
/-! # Graupel with refused commands: the games with a record -/
noncomputable section
namespace Graupel.Heeded
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused.Proof
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {α : Type} {qH M q d h : ℕ}

theorem quiet : Quiet (Release.entries F T N) :=
  ⟨fun g w x r => by unfold Release.entries; split <;> rfl,
    fun g i run x => by rcases x with c | (_ | _ | _ | _ | _ | _ | _) <;> rfl, fun _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
theorem quiet_clear (κ) : Quiet (Release.clearEntries F T N κ) :=
  ⟨fun g w x r => by unfold Release.clearEntries; split <;> rfl,
    fun g i run x => by rcases x with c | (_ | _ | _ | _ | _ | _ | _) <;> rfl, fun _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
theorem quiet_marked : Quiet fun g x r => Release.Marks.marked F T N g (Release.entries F T N g x r) :=
  ⟨fun g w x r => congrArg (Release.Marks.marked F T N g) (quiet.log g w x r),
    fun g i run x => congrArg (Release.Marks.marked F T N g) (quiet.step g i run x), fun _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
theorem release_transfer (A) : forgeRelease F T N C A = Release.forge F T N C (behind F T N C A) := by
  refine Prog.Same.pr ?_ _
  unfold Release.play
  simp only [LawfulMonad.bind_assoc]
  exact .right _ fun d => recorded (M := model F T N) (R := refusal F T N) (I := fun _ => True)
    (fun _ _ _ => Leaves.of_forall (fun _ => trivial) _) (fun g _ => foretoldAt g) quiet (Release.goal F T N) A (d.1, _) _ _ trivial
theorem clear_transfer (A) : forgeClear F T N C A = Release.forgeClear F T N C (behind F T N C A) :=
  Prog.Same.pr (.right _ fun κ => .right _ fun _ => .right _ fun _ => recorded (M := model F T N) (R := refusal F T N)
    (I := fun _ => True) (fun _ _ _ => Leaves.of_forall (fun _ => trivial) _) (fun g _ => foretoldAt g) (quiet_clear κ)
    (Release.goal F T N) A (κ.table, _) _ _ trivial) _
theorem marked_transfer (win) (A : Threshold.Adversary (scheme F T N) α) :
    successMarked F T N C win A = Release.Marks.success F T N win C (behind F T N C A) := by
  refine Prog.Same.pr ?_ _
  unfold Release.Marks.play
  simp only [LawfulMonad.bind_assoc]
  exact .right _ fun d => recorded (M := model F T N) (R := refusal F T N) (I := fun _ => True)
    (fun _ _ _ => Leaves.of_forall (fun _ => trivial) _) (fun g _ => foretoldAt g) quiet_marked win A (d.1, _) _ _ trivial
theorem quiet_marked_clear (κ) : Quiet fun g x r => Release.Marks.marked F T N g (Release.clearEntries F T N κ g x r) :=
  ⟨fun g w x r => congrArg (Release.Marks.marked F T N g) ((quiet_clear κ).log g w x r),
    fun g i run x => congrArg (Release.Marks.marked F T N g) ((quiet_clear κ).step g i run x), fun _ _ => rfl,
    fun _ _ _ _ _ _ _ => rfl⟩
theorem marked_clear_transfer (win) (A : Threshold.Adversary (scheme F T N) α) :
    successClear F T N C win A = Release.Marks.successClear F T N win C (behind F T N C A) :=
  Prog.Same.pr (.right _ fun κ => .right _ fun _ => .right _ fun _ => recorded (M := model F T N) (R := refusal F T N)
    (I := fun _ => True) (fun _ _ _ => Leaves.of_forall (fun _ => trivial) _) (fun g _ => foretoldAt g) (quiet_marked_clear κ)
    win A (κ.table, _) _ _ trivial) _
theorem releaseTransfers : ReleaseTransfers := fun _ F T N C => by
  refine ⟨fun A => ⟨release_transfer A, clear_transfer A⟩, fun _ win A => ⟨marked_transfer win A, marked_clear_transfer win A⟩,
    fun _ A => ⟨?_, ?_⟩, fun κ x => ⟨fun g => forget_answer (Release.clearEntries F T N κ) x g,
      fun g => forget_answer (fun g x r => Release.Marks.marked F T N g (Release.clearEntries F T N κ g x r)) x g⟩⟩
  · unfold Release.play Model.play
    rw [_root_.map_bind]
    refine congrArg (_ >>= ·) (funext fun ⟨pub, state, shared⟩ => ?_)
    refine (forget (M := model F T N) (Release.entries F T N) _ ⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩ []).trans ?_
    exact congrArg (fun s => (A (pub, s)).serve (model F T N).answer _) (funext fun i => by congr)
  · unfold Release.Marks.play Model.play
    rw [_root_.map_bind]
    refine congrArg (_ >>= ·) (funext fun ⟨pub, state, shared⟩ => ?_)
    refine (forget (M := model F T N) (fun g x r => Release.Marks.marked F T N g (Release.entries F T N g x r)) _
      ⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩ []).trans ?_
    exact congrArg (fun s => (A (pub, s)).serve (model F T N).answer _) (funext fun i => by congr)
theorem release_quantum {B : QuantumAdversary F T N} (u : B.Caps Move.isOracle 1 q d h) :
    forgeRelease F T N C B.shadow = Release.forge F T N C (quantumBehind F T N C B).shadow :=
  (release_transfer _).trans (Prog.Same.pr (.left (.right _ fun _ => .serve (.of_alike (alike_behind u _)) _ _) _) _)
theorem clear_quantum {B : QuantumAdversary F T N} (u : B.Caps Move.isOracle 1 q d h) :
    forgeClear F T N C B.shadow = Release.forgeClear F T N C (quantumBehind F T N C B).shadow :=
  (clear_transfer _).trans (Prog.Same.pr (.right _ fun _ => .right _ fun _ => .right _ fun _ =>
    .left (.serve (.of_alike (alike_behind u _)) _ _) _) _)
theorem marked_quantum {B : Quantum.Attacker (Given E) (Move (scheme F T N)) Move.Reply α} (u : B.Caps Move.isOracle 1 q d h) (win) :
    successMarked F T N C win B.shadow = Release.Marks.success F T N win C (quantumBehind F T N C B).shadow :=
  (marked_transfer win _).trans (Prog.Same.pr (.left (.right _ fun _ => .serve (.of_alike (alike_behind u _)) _ _) _) _)
theorem marked_clear_quantum {B : Quantum.Attacker (Given E) (Move (scheme F T N)) Move.Reply α} (u : B.Caps Move.isOracle 1 q d h)
    (win) : successClear F T N C win B.shadow = Release.Marks.successClear F T N win C (quantumBehind F T N C B).shadow :=
  (marked_clear_transfer win _).trans (Prog.Same.pr (.right _ fun _ => .right _ fun _ => .right _ fun _ =>
    .left (.serve (.of_alike (alike_behind u _)) _ _) _) _)
theorem atRelease_holds : UnforgeableAtRelease := fun E F T N C ε A qH M a b c e r u =>
  (release_transfer A).trans_le (unforgeable_at_release E F T N C ε _ qH M a b c e r (bounded u))
theorem quantumAtRelease_holds : QuantumUnforgeableAtRelease := fun E F T N C ε B q d h M a b c e r u m =>
  (release_quantum u).trans_le (quantum_unforgeable_at_release E F T N C ε (quantumBehind F T N C B) q d h M a b c e r
    (caps_behind u) fun x => sends_behind u (m x))
theorem inClear_holds : UnforgeableInClear := fun E F T N C ε M a b c e r =>
  ⟨fun A qH u => (clear_transfer A).trans_le ((unforgeable_in_clear E F T N C ε M a b c e r).1 _ qH (bounded u)),
    fun B q d h u m => (clear_quantum u).trans_le ((unforgeable_in_clear E F T N C ε M a b c e r).2 (quantumBehind F T N C B)
      q d h (caps_behind u) fun x => sends_behind u (m x))⟩
theorem oneMoreAtRelease_holds : OneMoreAtRelease := fun E F T N C ε A qH M n a b c e r u =>
  (marked_transfer _ A).trans_le (one_more_unforgeable_at_release E F T N C ε (behind F T N C A) qH M n a b c e r fun x =>
    ⟨run_law (u x).1, run_law (u x).2.1, run_leaves (u x).2.2⟩)
theorem quantumOneMoreAtRelease_holds : QuantumOneMoreAtRelease := fun E F T N C ε B q d h M n a b c e r u m =>
  (marked_quantum u _).trans_le (quantum_one_more_unforgeable_at_release E F T N C ε (quantumBehind F T N C B) q d h M n
    a b c e r (caps_behind u) fun x => ⟨sends_behind u (m x).1, leaves_behind u (fun x => (m x).2) x⟩)
theorem strongAtRelease_holds : StrongAtRelease := fun E F T N C ε A qH M a b c e r u =>
  (marked_transfer _ A).trans_le (strongly_unforgeable_at_release E F T N C ε (behind F T N C A) qH M a b c e r fun x =>
    ⟨run_law (u x).1, run_law (u x).2⟩)
theorem quantumStrongAtRelease_holds : QuantumStrongAtRelease := fun E F T N C ε B q d h M a b c e r u m =>
  (marked_quantum u _).trans_le (quantum_strongly_unforgeable_at_release E F T N C ε (quantumBehind F T N C B) q d h M
    a b c e r (caps_behind u) fun x => sends_behind u (m x))
theorem releaseWith {x y} (k : Release.UnforgeableWith x y) : ReleaseWith x y := fun E F T N C ε A qH M a b c e r u =>
  (release_transfer A).trans_le (k E F T N C ε (behind F T N C A) qH M a b c e r (bounded u))
theorem releaseFromStandard : ReleaseFromStandard := fun x hx =>
  ⟨fun y hy => ⟨releaseWith ((release_from_standard x hx).1 y hy).1, fun E F T N C ε B q d h M a b c e r u m =>
    (release_quantum u).trans_le (((release_from_standard x hx).1 y hy).2 E F T N C ε (quantumBehind F T N C B) q d h M
      a b c e r (caps_behind u) fun x => sends_behind u (m x))⟩,
    fun n pre S a b => releaseWith ((release_from_standard x hx).2 n pre S a b)⟩
theorem listed {A : ManyAdversary F T N} {n : ℕ}
    (u : ∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M ∧ Leaves (·.2.2.length ≤ n) (A x)) (x) :
    Law.Calls Move.isOracle (behind F T N C A x) qH ∧ Law.Calls (!Move.isOracle ·) (behind F T N C A x) M ∧
      Leaves (·.2.2.length ≤ n) (behind F T N C A x) := ⟨run_law (u x).1, run_law (u x).2.1, run_leaves (u x).2.2⟩
theorem listed_quantum {B : QuantumManyAdversary F T N} {n : ℕ} (u : B.Caps Move.isOracle 1 q d h)
    (m : ∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M ∧ Leaves (·.2.2.length ≤ n) (B.shadow x)) (x) :
    Law.Calls (!Move.isOracle ·) ((quantumBehind F T N C B).shadow x) M ∧
      Leaves (·.2.2.length ≤ n) ((quantumBehind F T N C B).shadow x) :=
  ⟨sends_behind u (m x).1, leaves_behind u (fun x => (m x).2) x⟩
theorem byLists : ByLists := ⟨fun E F T N C ε A qH M n a b c e r u =>
  (marked_transfer _ A).trans_le (list_unforgeable_at_release E F T N C ε (behind F T N C A) qH M n a b c e r (listed u)),
  fun E F T N C ε B q d h M n a b c e r u m => (marked_quantum u _).trans_le (quantum_list_unforgeable_at_release E F T N C ε
    (quantumBehind F T N C B) q d h M n a b c e r (caps_behind u) (listed_quantum u m))⟩
theorem byPoints : ByPoints := ⟨fun E F T N C ε A qH M n a b c e r u =>
  ⟨(marked_transfer _ A).trans_le (unforgeable_by_points E F T N C ε (behind F T N C A) qH M n a b c e r (listed u)),
    (marked_clear_transfer _ A).trans_le ((strongly_unforgeable_in_clear E F T N C ε M a b c e r).2.2.2.2.1
      (behind F T N C A) qH n (listed u))⟩,
  fun E F T N C ε B q d h M n a b c e r u m => ⟨(marked_quantum u _).trans_le (quantum_unforgeable_by_points E F T N C ε
    (quantumBehind F T N C B) q d h M n a b c e r (caps_behind u) (listed_quantum u m)),
    (marked_clear_quantum u _).trans_le ((strongly_unforgeable_in_clear E F T N C ε M a b c e r).2.2.2.2.2
      (quantumBehind F T N C B) q d h n (caps_behind u) (listed_quantum u m))⟩⟩
theorem oneMoreInClear : OneMoreInClear := ⟨fun E F T N C ε A qH M n a b c e r u =>
  (marked_clear_transfer _ A).trans_le ((strongly_unforgeable_in_clear E F T N C ε M a b c e r).1 (behind F T N C A) qH n (listed u)),
  fun E F T N C ε B q d h M n a b c e r u m => (marked_clear_quantum u _).trans_le
    ((strongly_unforgeable_in_clear E F T N C ε M a b c e r).2.1 (quantumBehind F T N C B) q d h n (caps_behind u) (listed_quantum u m))⟩
theorem strongInClear : StrongInClear := fun E F T N C ε M a b c e r =>
  ⟨fun A qH u => (marked_clear_transfer _ A).trans_le ((strongly_unforgeable_in_clear E F T N C ε M a b c e r).2.2.1
      (behind F T N C A) qH fun x => ⟨run_law (u x).1, run_law (u x).2⟩),
    fun B q d h u m => (marked_clear_quantum u _).trans_le ((strongly_unforgeable_in_clear E F T N C ε M a b c e r).2.2.2.1
      (quantumBehind F T N C B) q d h (caps_behind u) fun x => sends_behind u (m x))⟩
end Graupel.Heeded
