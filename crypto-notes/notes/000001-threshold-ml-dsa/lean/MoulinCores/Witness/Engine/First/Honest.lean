import MoulinCores.Witness.Engine.First.Honest.Batches
import MoulinCores.Witness.Engine.First.Honest.After
import MoulinCores.Witness.Engine.First.Honest.Join
import MoulinCores.Proof.Engine.Rules

/-! # An honest run of the first kind on the engine -/
namespace MoulinCores.Run.First
open Common Finset SeedEngine SeedEngine.Setting Honest MoulinCores.Witness

theorem signsOnRuns : SignsOnRuns := signsOnRuns_of (getsReady programsGood) signsAfter
/-- **On the row 13 of 25 beside 12, with all holders as the panel, an honest run of the first kind on the functionality can sign.** -/
theorem row_signs : ∃ F : Frame (Run.Witness.Tagged.row alone.dev), F.most = 128 ∧ ∀ C', ∃ (X : F.Rules ∅ C') (χ : F.Weights) (a₀ : F.Index)
    (g : Fin 3 ↪ F.Dg), Tagged (fun _ => univ) X (Common.q ^ 11) ∧
      ∀ c msg, 0 < (func X.profile X.matching).Pr (signing (fun _ => univ) X c ⟨1, 1⟩ χ a₀ g msg) := row_signs_of signsOnRuns

end MoulinCores.Run.First
