import Graupel.KeySeed.Refused.Statement
import Graupel.KeySeed.Proof
import Graupel.Tamper.Refused.Follows
/-! # Keys from seeds, behind the swap -/
noncomputable section
namespace Graupel.KeySeed.Refused.Deaf
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused
open Graupel.Tamper.Refused.Deaf (deaf)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
theorem follows : Threshold.Refused.Follows voidMove (Release.answer F T N) fun s => (void s.1, s.2) := fun x s => by
  have u := follows_model (deaf F T N) x s.1
  rcases x with z | ⟨i, run, (_ | _ | _ | _ | _) | x⟩ | i | ⟨c, x⟩
  all_goals
    refine (serve_call ..).trans ?_
    unfold Release.answer
    dsimp only
    rw [(serve_call ..).symm.trans u, ← comp_map, ← comp_map]
    rfl
theorem followsClear : Threshold.Refused.Follows voidMove (inClear F T N C).answer fun s => (s.1, void s.2.1, s.2.2) := fun x s => by
  have u := follows_model (deaf F T N) x s.2.1
  rcases x with z | ⟨i, run, (_ | _ | _ | _ | _) | x⟩ | i | ⟨c, x⟩
  all_goals
    refine (serve_call ..).trans ?_
    unfold inClear Release.clearAnswer
    dsimp only
    rw [(serve_call ..).symm.trans u, ← comp_map, ← comp_map, ← comp_map, ← comp_map]
    rfl
theorem start_void (κ) : Leaves (fun y => void y.2.1 = y.2.1) ((atRelease F T N C).start κ) := fun _ _ => void_start ..
theorem exact (B : Adversary F T N) :
    (strictRelease F T N C).chance B = (atRelease F T N C).chance ((scheme F T N).swap.run B) ∧
    (strictClear F T N C).chance B = (inClear F T N C).chance ((scheme F T N).swap.run B) := by
  rw [swap_eq]
  refine ⟨Prog.Same.pr ?_ _, Prog.Same.pr ?_ _⟩
  · exact Proof.same_leaves (P := fun y => void y.2.1 = y.2.1)
      (Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun κ _ => start_void F T N C κ) fun y e =>
      .of_eq ((follows F T N).same B y.1 (congrArg (·, y.2.2) e) fun r => Release.goal F T N r.2.2 r.1 r.2.1)
  · exact Proof.same_leaves (P := fun y => void y.2.2.1 = y.2.2.1)
      (Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun κ _ => Leaves.map _ (start_void F T N C κ)) fun y e =>
      .of_eq ((followsClear F T N C).same B y.1 (congrArg (fun g => (y.2.1, g, y.2.2.2)) e) fun r =>
        Release.goal F T N r.2.2.2 r.1 r.2.2.1)
theorem unforgeable : Unforgeable := fun E F T N C ε A qH qS M D tn most few pos right caps hq => by
  intro B limit
  obtain ⟨e, e'⟩ := tied E F T N C B
  obtain ⟨u, u'⟩ := exact F T N C (unseeded A)
  exact ⟨((transfer _ _ _ _ _ _ _ A).1 qS D hq).trans (add_le_add ((u.trans e).trans_le
    (unforgeable_at_release E F T N C ε B qH M tn most few pos right (swap_calls caps))) le_rfl),
    ((transfer _ _ _ _ _ _ _ A).1 qS D hq).trans (add_le_add ((u'.trans e').trans_le
      ((unforgeable_in_clear E F T N C ε M tn most few pos right).1 B qH (swap_calls caps))) le_rfl)⟩
theorem release_le (l f g) : (Graupel.Release.goal F T N l f g).Le ((Graupel.Release.goal F T N l).voided f g) := by
  simp only [Graupel.Release.goal, Goal.voided, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind]
  exact Prog.Le.bind fun v => Prog.Le.ret fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, Proof.protects_voided b⟩, fun y z => by
    rw [Tamper.Refused.Deaf.released_voided]; exact Proof.new_voided (c y z)⟩
theorem atLeast : Stricter := fun _ F T N _ _ =>
  ⟨Prog.Le.pr _ (Prog.Le.bind fun _ => Prog.Le.bind fun _ => release_le F T N _ _ _),
    Prog.Le.pr _ (Prog.Le.bind fun _ => Prog.Le.bind fun _ => release_le F T N _ _ _)⟩
end Graupel.KeySeed.Refused.Deaf
