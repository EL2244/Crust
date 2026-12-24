import MoulinCores.Witness.Engine.Runs.MailSigns
import MoulinCores.Witness.Engine.Runs.CarriedSigns
import MoulinCores.Witness.Engine.Runs.Won
import MoulinCores.Proof.Engine.Rules

/-! # Serac on the engine: a run on messages, and a run that carries blocks -/
namespace MoulinCores.Run
open Common SeedEngine SeedEngine.Setting Honest

theorem signsOnEngine : SignsOnEngine := Honest.signsOnEngine programsGood
theorem carriesOnRuns : CarriesOnRuns := Honest.carriesOnRuns programsGood signsAt
/-- **On the row 17 of 25 beside 8, on nine slots with packed places, an honest run on messages can sign.** -/
theorem row_signsOnEngine : ∃ F : Frame Witness.seventeen, F.most = 128 ∧ Fintype.card F.Position = 9 ∧
    ∀ C', ∃ (X : F.Rules ∅ C') (write : _) (a₀ : F.Index) (g : F.Dg), Joined X (Common.q ^ 11) ∧ (∀ P r y, X.read P r (write r y) = some y) ∧
      (∀ (o : F.Order) x, (o.program' (X.layout o)).Checked x → ((o.program' (X.layout o)).bundle x).isSome) ∧ ∀ c, ∃ back, ∀ lead msg,
      0 < (real X.profile).Pr (signingOn ⟨1, 1⟩ (F.mailPorts ∅ C') (mailCoordinator X c write lead back a₀ g msg) msg [msg]) :=
  Honest.row_signsOnEngine programsGood
/-- **On the same row a run that carries blocks can sign.** -/
theorem row_carries : ∃ F : Frame Witness.seventeen, F.most = 128 ∧ Fintype.card F.Position = 9 ∧ ∀ C', ∃ (X : F.Rules ∅ C')
    (a₀ : F.Index) (g : Fin 4 ↪ F.Dg), Joined X (Common.q ^ 11) ∧ ∀ c msg₀ msg,
      0 < (func X.profile X.matching).Pr (signingOn ⟨2, 1⟩ (F.runPorts ∅ C') (carrier X c a₀ g msg₀ msg) msg [msg₀, msg]) :=
  Honest.row_carries programsGood signsAt

end MoulinCores.Run
