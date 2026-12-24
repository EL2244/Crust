import MoulinCores.Witness.Engine.Honest.Signs
import MoulinCores.Witness.Engine.Honest.OnEngine
import MoulinCores.Proof.Engine.Rules
import SeedEngine.Proof.Honest

/-! # Honest runs of Serac on the engine -/
namespace MoulinCores.Run
open Common SeedEngine SeedEngine.Setting Honest

theorem batchesPass : BatchesPass := Honest.batchesPass programsGood
theorem signsOnRuns : SignsOnRuns := Honest.signsOnRuns programsGood
theorem passesOnEngine : PassesOnEngine := Honest.passesOnEngine programsGood Proof.Honest.passesAlways
/-- **On the row 17 of 25 beside 8 an honest run on the functionality can sign.** -/
theorem row_signs : ∃ F : Frame Witness.seventeen, F.most = 128 ∧ ∀ C', ∃ (X : F.Rules ∅ C') (a₀ : F.Index) (g : Fin 3 ↪ F.Dg),
    Joined X (Common.q ^ 11) ∧ (∀ c, ∃ hash, Apart (F := F) (C' := C') c hash) ∧
    ∀ c msg, 0 < (func X.profile X.matching).Pr (signing X c ⟨1, 1⟩ a₀ g msg) := Honest.row_signs programsGood

end MoulinCores.Run
