import Graupel.Tamper.Refused.Follows
import Graupel.Tamper.Main
/-! # The bounds after a change, behind the swap -/
noncomputable section
namespace Graupel.Tamper.Refused.Deaf
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
theorem opening_void : Leaves (fun y => void y.2.2 = y.2.2) (opening F T N C) :=
  Leaves.map _ (Leaves.of_forall (fun y : Keys × (Party → State E) =>
    void_start (S := scheme F T N) y.1.table C.toList y.2 ()) (dealer F T N))
theorem carries : Carries := fun E F T N C A => by
  refine ⟨fun m => Prog.Same.pr ?_ _, fun test => Prog.Same.pr ?_ _, fun _ _ h x =>
    ⟨calls_swapBy (marks F T N fun _ _ _ => rfl) (h x).1, calls_swapBy (marks F T N fun _ _ _ => rfl) (h x).2⟩⟩
  · exact Proof.same_leaves (opening_void F T N C) fun y e => .of_eq ((follows F T N C).same A y.1
      (congrArg (fun g => (false, y.2.1, g)) e) fun r => (fun forged => r.2.1 ∧ Short r.2.2.1 ∧ forged) <$> goal F T N m r.1 r.2.2.2)
  · exact Proof.same_leaves (opening_void F T N C) fun y e => .of_eq ((followsAt F T N C test).same A y.1
      (congrArg (fun g => ((false, y.2.1, g), [])) e) fun r =>
        (fun forged => r.2.1.1 ∧ Short r.2.1.2.1 ∧ forged) <$> Graupel.Release.goal F T N r.2.2 r.1 r.2.1.2.2)
variable {F T N} {B : QuantumAdversary F T N} {q d h M : ℕ}
theorem lifts (u : B.Caps (isOracle F T N) 1 q d h) : (B.inside (swap F T N)).Caps (isOracle F T N) 1 q d h ∧
    ∀ y, Alike ((swap F T N).run B.shadow y) ((B.inside (swap F T N)).shadow y) :=
  lifts_swapBy (marks F T N fun _ _ _ => rfl) (passes F T N) u
theorem sends (u : B.Caps (isOracle F T N) 1 q d h) (m : ∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M) (y) :
    Law.Calls (!isOracle F T N ·) ((B.inside (swap F T N)).shadow y) M :=
  (((lifts u).2 y).calls_iff M).1 (calls_swapBy (marks F T N fun _ _ _ => rfl) (m y))
theorem lifted : Lifts := fun _ F T N => ⟨deaf F T N, fun _ _ _ _ _ u => ⟨(lifts u).1, (lifts u).2, sends u⟩⟩
theorem forge_alike {A A' : Adversary F T N} (e : ∀ y, Alike (A y) (A' y)) (m) : forge F T N C m A = forge F T N C m A' :=
  Prog.Same.pr (.right _ fun _ => .left (.serve (.of_alike (e _)) _ _) _) _
theorem forgeAt_alike {A A' : Adversary F T N} (e : ∀ y, Alike (A y) (A' y)) (test) :
    Release.forge F T N C test A = Release.forge F T N C test A' :=
  Prog.Same.pr (.right _ fun _ => .left (.serve (.of_alike (e _)) _ _) _) _
theorem unforgeable : Unforgeable := fun E F T N C ε A qH M a b c d e f =>
  ((carries E F T N C A).1 _).trans_le (unforgeable_after_tampering E F T N C ε _ qH M a b c d e ((carries E F T N C A).2.2 _ _ f))
theorem quantum : QuantumUnforgeable := fun E F T N C ε _ q d h M a b c e r u m =>
  (((carries E F T N C _).1 _).trans (forge_alike C (lifts u).2 _)).trans_le
    (quantum_unforgeable_after_tampering E F T N C ε _ q d h M a b c e r (lifts u).1 (sends u m))
theorem carried {test : ∀ {E}, Release.Test E} {n} (k : Release.UnforgeableBy test n ∧ Release.QuantumUnforgeableBy test n) :
    UnforgeableBy test n := fun E F T N C ε a b c e r =>
  ⟨fun A qH M f => ((carries E F T N C A).2.1 _).trans_le (k.1 E F T N C ε _ qH M a b c e r ((carries E F T N C A).2.2 _ _ f)),
    fun _ q d h M u m => (((carries E F T N C _).2.1 _).trans (forgeAt_alike C (lifts u).2 _)).trans_le
      (k.2 E F T N C ε _ q d h M a b c e r (lifts u).1 (sends u m))⟩
theorem atLeast : Stricter := fun _ F T N _ _ => by
  refine ⟨fun m => ?_, fun test => ?_⟩ <;> refine Prog.Le.pr _ (Prog.Le.bind fun y => Prog.Le.bind fun r => ?_) <;>
    simp only [goal, Graupel.Release.goal, Goal.voided, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind, _root_.map_bind, map_pure]
  · exact Prog.Le.bind fun v => Prog.Le.ret fun ⟨p, q, ⟨a, b⟩, c⟩ => ⟨p, q, ⟨a, Proof.protects_voided b⟩, unsigned_voided F T N c⟩
  · exact Prog.Le.bind fun v => Prog.Le.ret fun ⟨p, q, ⟨a, b⟩, c⟩ => ⟨p, q, ⟨a, Proof.protects_voided b⟩, fun y z => by
      rw [released_voided]; exact Proof.new_voided (c y z)⟩
end Graupel.Tamper.Refused.Deaf
