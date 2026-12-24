import Graupel.IdealKeygen.Counts.Refused.Statement
import Graupel.IdealKeygen.Counts.Main
import Graupel.IdealKeygen.Refused.Proof
/-! # The further counts after the ideal key generation, behind the swap -/
noncomputable section
namespace Graupel.IdealKeygen.Counts.Refused.Deaf
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused
open Graupel.Tamper (Short)
open Graupel.Tamper.Refused.Deaf (deaf opening_void entries_step)
open Graupel.IdealKeygen.Refused.Deaf (outer' follows)
open Graupel.IdealKeygen.Written (Count ora)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
theorem input_voided (p x) : input p (voided (S := scheme F T N) x) = input p x := by
  rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
theorem hosting_step (i run x g) : hosting F T N ora (Written.primitives F C) (.step i run (voided x)) (void g, ()) =
    (fun r => (r.1, void r.2.1, r.2.2)) <$> hosting F T N ora (Written.primitives F C) (.step i run x) (g, ()) := by
  simp only [hosting, Proof.corrupt_voided, (deaf F T N).allows, Proof.voided_isLeft, Proof.unstarted_voided, input_voided]
  split_ifs
  · rw [← comp_map]; rfl
  · rfl
theorem followsCoin (count : Count) :
    Threshold.Refused.Follows (swapBeside (swapBeside voidMove)) (Written.answer F T N C count) (outer' F T N) := fun x s => by
  have u := follows F T N C count.test x s
  obtain ⟨drawn, ⟨changed, κ, g⟩, l⟩ := s
  rcases x with ((z | ⟨i, run, x⟩ | i | ⟨c, x⟩) | d) | c
  · refine (serve_call ..).trans ?_
    simp only [Written.answer, Move.isOracle, or_true, if_true]
    rfl
  · refine (serve_call ..).trans ?_
    simp only [Written.answer, Move.isOracle, Bool.false_eq_true, or_false]
    split_ifs
    · rw [hosting_step, ← comp_map, ← comp_map]
      exact congrArg (· <$> _) (funext fun r => congrArg (fun k => (r.1, drawn, (changed, κ, void r.2.1), k ++ l)) (entries_step ..))
    · rfl
  · refine (serve_call ..).trans ?_
    simp only [Written.answer, Move.isOracle, Bool.false_eq_true, or_false]
    split_ifs <;> rfl
  · exact x.elim
  all_goals exact (serve_call ..).trans ((congrArg (Prog.via ora) ((serve_call ..).symm.trans u)).trans (via_map ..))
theorem carries : Carries := fun E F T N C => by
  refine ⟨fun A => ⟨Prog.Same.pr ?_ _, fun seeds test => Prog.Same.pr ?_ _⟩, fun Ω A => ⟨fun coin count => Prog.Same.pr ?_ _,
    fun _ _ h x => ⟨calls_swapBy (IdealKeygen.Refused.Deaf.marks F T N fun _ _ _ => rfl) (h x).1, calls_swapBy (IdealKeygen.Refused.Deaf.marks F T N fun _ _ _ => rfl) (h x).2⟩⟩⟩
  · exact Proof.same_leaves (P := fun y => void y.2.2 = y.2.2) (Leaves.map _ (opening_void F T N C)) fun y e =>
      .of_eq ((follows F T N C _).same A y.1 (congrArg (fun g => (false, (false, y.2.1, g), [])) e) fun r =>
        (fun forged => r.2.2.1.1 ∧ Short r.2.2.1.2.1 ∧ forged) <$> goal F T N .opened r.1 r.2.2.1.2.2)
  · exact .right _ fun κ => .right _ fun a => .right _ fun K => .of_eq ((follows F T N C test).same A _
      (congrArg (fun g => (false, (false, κ, g), [])) (void_start ..)) fun r =>
        (fun forged => r.2.2.1.1 ∧ Short r.2.2.1.2.1 ∧ forged) <$> Graupel.Release.goal F T N r.2.2.2 r.1 r.2.2.1.2.2)
  · exact .right _ fun ω => .right _ fun κ => .right _ fun a => .right _ fun K => .of_eq ((followsCoin F T N C count).same A _
      (congrArg (fun g => (false, (false, κ, g), [])) (void_start ..)) fun r =>
        (fun forged => r.2.2.1.1 ∧ Short r.2.2.1.2.1 ∧ forged) <$> (count.goal F T N r.2.2.2 r.1 r.2.2.1.2.2).via ora)
theorem atOpening : AtOpening := fun E F T N C ε A qH M a b c d e f =>
  ((carries E F T N C).1 A).1.trans_le (unforgeable_at_opening_after_ideal_keygen E F T N C ε _ qH M a b c d e
    ((IdealKeygen.Refused.Deaf.carries E F T N C A).2 _ _ f))
theorem fromOneCoin : FromOneCoin := fun count E F T N C ε Ω coin A qH M a b c d e f g =>
  (((carries E F T N C).2 Ω A).1 coin count).trans_le
    (unforgeable_from_one_coin count E F T N C ε Ω coin _ qH M a b c d e f (((carries E F T N C).2 Ω A).2 _ _ g))
theorem lifted : Lifts := fun _ F T N _ _ _ _ _ M u =>
  have l := lifts_swapBy (IdealKeygen.Refused.Deaf.marks F T N fun _ _ _ => rfl) (IdealKeygen.Refused.Deaf.passes F T N) u
  ⟨l.1, l.2, fun m y => ((l.2 y).calls_iff M).1 (calls_swapBy (IdealKeygen.Refused.Deaf.marks F T N fun _ _ _ => rfl) (m y))⟩
theorem quantumFromOneCoin : QuantumFromOneCoin := fun count E F T N C ε Ω coin B q d h M a b c e r s u m => by
  have l := lifted E F T N Ω B q d h M u
  refine ((((carries E F T N C).2 Ω _).1 coin count).trans ?_).trans_le
    (quantum_unforgeable_from_one_coin count E F T N C ε Ω coin _ q d h M a b c e r s l.1 (l.2.2 m))
  exact Prog.Same.pr (.right _ fun _ => .right _ fun _ => .right _ fun _ => .right _ fun _ =>
    .left (.serve (.of_alike (l.2.1 _)) _ _) _) _
theorem atLeast : Stricter := fun _ F T N _ => by
  refine ⟨fun A => ⟨Prog.Le.pr _ (Prog.Le.bind fun _ => Prog.Le.bind fun r => ?_), fun _ _ => Prog.Le.pr _
    (Prog.Le.bind fun _ => Prog.Le.bind fun _ => Prog.Le.bind fun _ => Prog.Le.bind fun r => ?_)⟩, fun _ _ _ count => Prog.Le.pr _
    (Prog.Le.bind fun _ => Prog.Le.bind fun _ => Prog.Le.bind fun _ => Prog.Le.bind fun _ => Prog.Le.bind fun r => ?_)⟩
  rotate_left 2
  cases count
  all_goals
    simp only [Count.goal, goal, Graupel.Release.goal, Goal.voided, Model.forged, Model.valid, via_bind, via_pure, LawfulMonad.bind_assoc, pure_bind, _root_.map_bind, map_pure]
    refine Prog.Le.bind fun v => Prog.Le.ret fun ⟨p, q, ⟨a, b⟩, c⟩ => ⟨p, q, ⟨a, Proof.protects_voided b⟩, ?_⟩
    first
      | exact Tamper.Refused.Deaf.unsigned_voided F T N c
      | exact fun y z => by rw [Tamper.Refused.Deaf.released_voided]; exact Proof.new_voided (c y z)
end Graupel.IdealKeygen.Counts.Refused.Deaf
