import MoulinMajority.Witness.Controls.RunJoin
import MoulinMajority.Witness.PackedControls.GameSame
noncomputable section
namespace MoulinMajority.Packed.Ablation.Game
open MoulinMajority.Ablation.Game (Member OpensC StopsC AlwaysC answerC stepC worthC Beats BeatsStop not_opens_of not_stops_of)
open Classical Function Shared.Games Moulin.Proof Common
variable {G : Setup}

def FitBeats : Prop := BeatsStop (memberG false true) true
def SquareBeats : Prop := Beats (memberG true false) true

theorem memberG_eq (P : Plan) (t : Task G) (i : Party G) : memberG true true P t i = P.party t i := same G P t i
theorem answerG_eq (ρ : Task G → Plan) {m : Type → Type} [Monad m] (μ : Mode G m) :
    answerC (memberG true true) true ρ μ = answer ρ μ := by
  funext x w
  cases x with
  | abort c => simp only [answerC, answer, true_implies]; rfl
  | start j t => simp only [answerC, answer, memberG_eq]
  | _ => rfl
theorem stepG_eq {U : Above G} (ρ : Task G → Plan) (μ : Mode G (Laws U)) : stepC (memberG true true) true ρ μ = step ρ μ := by
  funext x z; simp only [stepC, step, answerG_eq]
theorem worthG_eq {U : Above G} {α : Type} (ρ : Task G → Plan) (μ : Mode G (Laws U)) (pay : Pay U α)
    (A : Prog (Move G) Move.Reply α) (s : U.σ) : worthC (memberG true true) true ρ μ pay A s = worth ρ μ pay A s := by
  unfold worthC worth; rw [stepG_eq]
theorem opensG_iff : OpensC Setup.Ok (memberG true true) true ↔ EarlyOpenings := by
  simp only [OpensC, AlwaysC, EarlyOpenings, Always, worthG_eq]
theorem stopsG_iff : StopsC Setup.Ok (memberG true true) true ↔ CheckSound := by
  simp only [StopsC, AlwaysC, CheckSound, Always, worthG_eq]

theorem controls_of (stops : CheckSound) (opens : EarlyOpenings) (h1 : FitBeats) (h2 : SquareBeats) : Controls :=
  ⟨same, ⟨stopsG_iff.2 stops, not_stops_of h1⟩, ⟨opensG_iff.2 opens, not_opens_of h2⟩⟩
end MoulinMajority.Packed.Ablation.Game
