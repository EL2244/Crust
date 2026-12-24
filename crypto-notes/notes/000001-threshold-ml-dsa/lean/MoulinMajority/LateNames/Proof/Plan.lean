import MoulinMajority.LateNames.Statement
import MoulinMajority.Proof.All
/-! # The steps of the proof for the game with late names

Each step of the proof for Model/Game is a claim on all programs under a host that answers one move at a time. Here the host first
takes the late names, so each fact on one move holds at the renamed state. -/
noncomputable section
namespace MoulinMajority
open Classical Finset Function Shared.Games Moulin.Proof Common Moulin.Proof.Box MoulinMajority.IdealSigner
open scoped ENNReal
variable {G : Setup} {α : Type} (ρ : Task G → Plan) {U : Above G}

def stepLate (μ : Mode G (Laws U)) (x : Move G) (z : World G × U.σ) : PMF (x.Reply × World G × U.σ) := step ρ μ x (z.1.late ρ x, z.2)
def worthLate (μ : Mode G (Laws U)) (pay : Pay U α) (A : Prog (Move G) Move.Reply α) (s : U.σ) : ℝ≥0∞ :=
  Hop.val (stepLate ρ μ) (fun a z => pay a z.2) A (.empty, s)
def AlwaysLate (p : ∀ (G : Setup) (ρ : Task G → Plan) (U : Above G), (Mode G (Laws U) → ℝ≥0∞) → Prop) : Prop :=
  ∀ G α ρ U (pay : Pay U α) A s, G.Ok → Fitting ρ → U.Ok pay → p G ρ U fun μ => worthLate ρ μ pay A s
def CheckSoundLate : Prop := AlwaysLate fun G ρ U W => ∀ aim,
  W (mode' ρ U false aim 0) ≤ W (mode' ρ U true aim 0) + G.maxRuns * .ofReal (2 ^ (-329.2 : ℝ))
def RedrawsLate : Prop := AlwaysLate fun _ ρ U W => ∀ k, W (mode' ρ U true (·.redraw ρ) k) ≤ W (mode' ρ U true (·.redraw ρ) (k + 1))
def upperLate (g : Oracles) (last : α → State G → X Bool) (A : Adversary G α) : ℝ≥0∞ :=
  worthLate Task.plan (mode' Task.plan (later G g) true World.ideal G.maxRuns) (paid g last) (A ()) (GameState.init.2, false)
def SimulationLate : Prop := ∀ (G : Setup) g (A : Adversary G Win), G.Ok → upperLate g (adversaryWins true) A ≤
  G.maxRuns / 2 ^ 690 + .ofReal (samplerFactor G) * fixed g ((idealGame G.caps).play ((simulatorLate G).run A)) true
def SimulatedLate : Prop := ∀ (G : Setup) (A : Adversary G Win), G.Ok →
  (gameLate (adversaryWins true)).chance A ≤ checkError G + samplerFactor G * (idealGame G.caps).chance ((simulatorLate G).run A)
end MoulinMajority
