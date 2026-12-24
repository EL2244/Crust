import Cost.Proof.Sim
import Rime.Counted.Proof.Library.Programs.AlgTab
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rime.Counted.Library.Programs
open Classical Function Shared.Games Shared.GamesRime Rime.Counted.Library.Named Cost.Val Common
open Cost.Data (code)
open Common (Layer Nothing)
open scoped ENNReal
variable {Q α γ β₀ I' Q' α' : Type} {R : Q → Type} {δ : ℝ≥0∞}

theorem Sim.lands {J J₀ : Port Q R} (H : ∀ x u, J.call x u → J₀.call x u ∧ (∀ r w, J₀.reply x r w → J.reply x r w) ∧ J₀.fee x ≤ J.fee x)
    {P : β₀ → γ → ℕ → Prop} {p : Prog Q R β₀} {m : Run γ} (h : Sim δ J P p m) :
    Sim δ J₀ (fun a y g => ∃ g', g ≤ g' ∧ P a y g') p m := by
  induction h with
  | ret h => exact .ret ⟨0, le_rfl, h⟩
  | ask hc _ ih =>
    obtain ⟨a, b, c⟩ := H _ _ hc
    exact .ask a fun r w hr => (ih r w (b r w hr)).mono fun _ _ g ⟨g', u, v⟩ => ⟨_, by omega, v⟩
  | draw C b hC _ ih => exact .draw C b hC fun z hz => (ih z hz).mono fun _ _ g ⟨g', u, v⟩ => ⟨_, by omega, v⟩
  | alike h h' _ ih => exact .alike h h' ih
end Rime.Counted.Library.Programs
