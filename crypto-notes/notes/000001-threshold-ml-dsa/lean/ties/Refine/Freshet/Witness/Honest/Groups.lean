import Refine.Freshet.Statement.Prepare.Played
import Refine.Freshet.Proof.Prepare.Shape
/-! # The crate makes groups, and its shapes fit -/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust Spec

theorem shapes_fit {g : Group} : Shape.Fits ⟨[1], 0, 1, 1, 48, 15, 0⟩ g ∧ Shape.Fits ⟨[1], 0, 16 * g.s.span, g.s.span, 48, 15, 0⟩ g := by
  have : 1 ≤ g.s.span ∧ g.s.span ≤ 1024 := by unfold Setting.span; split_ifs <;> omega
  refine ⟨⟨⟨_, if_neg ?_⟩, by simp, by simp, by simp, by simp⟩, ⟨_, if_neg ?_⟩, by simp, by simp, by simp, by simp⟩ <;> dsimp only <;> omega
theorem groupsExist : GroupsExist := by
  intro X O x s m domain U fit
  obtain ⟨grp, e, h⟩ := spec_imp_exists ((groups O).1 x s m domain U)
  exact ⟨grp, _, e, ⟨U.wide, U.runs, h.1, fit⟩, rfl, shapes_fit⟩

end Refine.Freshet.Prepare.Honest
