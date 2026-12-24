import Graupel.IdealKeygen.Refused.Statement
import Graupel.IdealKeygen.Main
import Graupel.Tamper.Refused.Proof
/-! # The bounds after the ideal key generation, behind the swap -/
noncomputable section
namespace Graupel.IdealKeygen.Refused.Deaf
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused
open Graupel.Tamper (Short Change Named)
open Graupel.Tamper.Release (Opens Test)
open Graupel.Tamper.Refused.Deaf (noted followsAt opening_void)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (test : Test E)
abbrev outer' (s : Bool × (Bool × Keys × Config (scheme F T N)) × List Release.Entry) :
  Bool × (Bool × Keys × Config (scheme F T N)) × List Release.Entry := (s.1, noted F T N s.2)
theorem follows : Threshold.Refused.Follows (swapBeside (swapBeside voidMove)) (answer F T N C test) (outer' F T N) := fun x s => by
  rcases x with x | c
  · have u := followsAt F T N C test x s.2
    rcases x with (z | ⟨i, run, x⟩ | i | ⟨c, x⟩) | d
    case inl.ideal => exact x.elim
    all_goals
      refine (serve_call ..).trans ?_
      simp only [answer, onBelow, Sum.elim_inl, Sum.elim_inr, Move.isOracle, Bool.false_eq_true, or_false, or_true, if_true]
      try split_ifs
      all_goals first | rfl | (rw [(serve_call ..).symm.trans u, ← comp_map, ← comp_map]; rfl)
  · refine (serve_call ..).trans ?_
    simp only [answer]
    split_ifs
    · rfl
    · rw [← comp_map]; rfl
theorem marks {c : Call F T N → Bool} (h : ∀ i r x, c (.inl (.inl (.step i r (voided x)))) = c (.inl (.inl (.step i r x)))) (x) :
    Law.Calls (R := Reply F T N) c (swapBeside (swapBeside voidMove) x) (c x).toNat := by
  rcases x with ((z | ⟨i, run, x⟩ | i | ⟨c, x⟩) | d) | d
  case inl.inl.step => exact ⟨(congrArg Bool.toNat (h ..)).le, fun _ => trivial⟩
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
theorem passes (x) (h : isOracle F T N x) : swapBeside (swapBeside voidMove) x = call (R := Reply F T N) x := by
  rcases x with ((z | ⟨i, run, x⟩ | i | ⟨c, x⟩) | d) | d
  case inl.inl.step => cases h
  all_goals rfl
theorem carries : Carries := fun E F T N C A => by
  refine ⟨fun test => Prog.Same.pr ?_ _, fun _ _ h x =>
    ⟨calls_swapBy (marks F T N fun _ _ _ => rfl) (h x).1, calls_swapBy (marks F T N fun _ _ _ => rfl) (h x).2⟩⟩
  exact Proof.same_leaves (P := fun y => void y.2.2 = y.2.2) (Leaves.map _ (opening_void F T N C)) fun y e =>
    .of_eq ((follows F T N C test).same A y.1 (congrArg (fun g => (false, (false, y.2.1, g), [])) e) fun r =>
      (fun forged => r.2.2.1.1 ∧ Short r.2.2.1.2.1 ∧ forged) <$> Graupel.Release.goal F T N r.2.2.2 r.1 r.2.2.1.2.2)
theorem unforgeable : Unforgeable := fun E F T N C ε A qH M a b c d e f =>
  ((carries E F T N C A).1 _).trans_le (unforgeable_after_ideal_keygen E F T N C ε _ qH M a b c d e ((carries E F T N C A).2 _ _ f))
theorem lifted : Lifts := fun _ F T N _ _ _ _ M u =>
  have l := lifts_swapBy (marks F T N fun _ _ _ => rfl) (passes F T N) u
  ⟨l.1, l.2, fun m y => ((l.2 y).calls_iff M).1 (calls_swapBy (marks F T N fun _ _ _ => rfl) (m y))⟩
theorem quantum : QuantumUnforgeable := fun E F T N C ε B q d h M a b c e r u m => by
  have l := lifts_swapBy (marks F T N fun _ _ _ => rfl) (passes F T N) u
  refine (((carries E F T N C _).1 _).trans ?_).trans_le (quantum_unforgeable_after_ideal_keygen E F T N C ε _ q d h M a b c e r l.1
    fun y => ((l.2 y).calls_iff M).1 (calls_swapBy (marks F T N fun _ _ _ => rfl) (m y)))
  exact Prog.Same.pr (.right _ fun _ => .left (.serve (.of_alike (l.2 _)) _ _) _) _
theorem atLeast : Stricter := fun _ F T N _ _ _ => by
  refine Prog.Le.pr _ (Prog.Le.bind fun y => Prog.Le.bind fun r => ?_)
  simp only [Release.goal, Goal.voided, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind, _root_.map_bind, map_pure]
  exact Prog.Le.bind fun v => Prog.Le.ret fun ⟨p, q, ⟨a, b⟩, c⟩ => ⟨p, q, ⟨a, Proof.protects_voided b⟩, fun y z => by
    rw [Tamper.Refused.Deaf.released_voided]; exact Proof.new_voided (c y z)⟩
end Graupel.IdealKeygen.Refused.Deaf
