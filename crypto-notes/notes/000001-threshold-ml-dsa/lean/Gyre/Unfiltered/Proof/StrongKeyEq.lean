import Gyre.Unfiltered.Proof.Base1
import Gyre.Unfiltered.Proof.StrongPlan
open Common

noncomputable section
namespace Gyre.Unfiltered

theorem gameListingEq : GameListingEq := by
  intro α 𝒜 A fin void last
  unfold gameListing setup
  generalize keygen (S := Fq) A = c
  simp only [bind_assoc]
  refine congrArg _ (funext fun rho => congrArg _ (funext fun ⟨squares, c1⟩ => congrArg _ (funext fun ⟨cubes, c2⟩ =>
    congrArg _ (funext fun ⟨_, c3⟩ => ?_))))
  rcases c3 with (_ | ⟨s1, t₀⟩) | _ | _ <;> rfl

end Gyre.Unfiltered
