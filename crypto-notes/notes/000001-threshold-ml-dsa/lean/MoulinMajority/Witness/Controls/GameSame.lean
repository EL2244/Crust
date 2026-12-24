import MoulinMajority.Witness.Controls.Fit
import MoulinMajority.Witness.Controls.GameSpec
import MoulinMajority.Witness.Controls.Pad
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup}

theorem own_eq (P : Plan) (t : Task G) (i : Party G) : own P t i = P.party t i := by
  have hc : ∀ l n, checkF true P t i l n = P.check t i l n := fun l n => noFit.1 G P t i l n
  have hf : ∀ o, fieldF true P t i o = P.roundingMessage t i o := fun o => noPads.1 G P t i o
  simp only [own, memberC, engineC, Plan.party, Plan.engine, hc, hf]
  rfl
theorem answer_eq (ρ : Task G → Plan) {m : Type → Type} [Monad m] (μ : Mode G m) : answerC own true ρ μ = answer ρ μ := by
  funext x w
  cases x with
  | abort c => simp only [answerC, answer, true_implies]; rfl
  | start j t => simp only [answerC, answer, own_eq]
  | _ => rfl
theorem okC_false : okC false = Setup.Ok := by
  funext G; simp [okC]
theorem same : Same := ⟨fun _ => own_eq, fun _ ρ _ _ μ => answer_eq ρ μ, okC_false⟩
theorem stepC_eq {U : Above G} (ρ : Task G → Plan) (μ : Mode G (Laws U)) : stepC own true ρ μ = step ρ μ := by
  funext x z; simp only [stepC, step, answer_eq]
theorem worth_eq {U : Above G} {α : Type} (ρ : Task G → Plan) (μ : Mode G (Laws U)) (pay : Pay U α)
    (A : Prog (Move G) Move.Reply α) (s : U.σ) : worthC own true ρ μ pay A s = worth ρ μ pay A s := by
  unfold worthC worth; rw [stepC_eq]
theorem opensC_iff : OpensC Setup.Ok own true ↔ EarlyOpenings := by
  simp only [OpensC, AlwaysC, EarlyOpenings, Always, worth_eq]
theorem stopsC_iff : StopsC Setup.Ok own true ↔ CheckSound := by
  simp only [StopsC, AlwaysC, CheckSound, Always, worth_eq]
theorem opensC_iff' : OpensC (okC false) own true ↔ EarlyOpenings := by
  rw [okC_false]; exact opensC_iff
end MoulinMajority.Ablation.Game
