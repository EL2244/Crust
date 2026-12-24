import NilasRoot.Refused.Statement.Graupel
import NilasRoot.Refused.Proof.Born
import Graupel.Heeded.Proof.Claim
/-! # The join under Graupel -/
noncomputable section
namespace NilasRoot.Refused
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused.Proof Proof Graupel

theorem underGraupel : UnderGraupel := fun E F T N C B => by
  refine (born_le graupelHash (model F T N) C id 4 B).trans (adv_le_on (O := graupelOracles) (M := model F T N)
    (win' := (goal F T N .opened).heeded Output.refused)
    ((Threshold.Refused.plain _ _ _ _ _ (model F T N) Output.refused C Heeded.never).2 (inScheme B)) ?_
    (forged_eq (O := graupelOracles) (model F T N).bearing 4 _) (fun f g => forged_eq (O := graupelOracles) (model F T N) 4
      (Unsigned F T N .opened) f { g with log := g.log.heeded Output.refused }) _)
  rintro f g i ⟨b, n⟩
  have n := new_bearing.1 n
  refine ⟨((i _ _).2 fun _ _ h => h).2 ⟨protects_bearing.1 b, few (O := graupelOracles) (level := 4) (Sum.inr (0, ∅)) (by decide) n⟩, fun y => ?_⟩
  exact (congrFun released_heeded y).symm ▸ new_heeded (Model.New.mono _ _ (fun _ _ e => Log.Released.answered _ e)
    (Model.New.mono _ _ (fun _ _ e => Log.Answered.approved _ e) n).tighten)
theorem graupelLine : GraupelLine := fun _ _ _ _ _ _ A => (Heeded.static_play A).mono fun _ ⟨_, k⟩ _ _ _ l => by
  cases l with
  | first => rfl
  | next _ _ _ u => obtain ⟨_, -, _, _, -, _, _, _, m, u⟩ := u; exact absurd u (k _ _ _ _ _ m _)
end NilasRoot.Refused
