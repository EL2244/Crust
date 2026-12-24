import MoulinHelped.LateNames.Statement
import MoulinHelped.Probed.Proof.All
/-! # The steps of the proof for the game with tests and late names

Each step of the proof for Probed/Model/Game is a claim on all programs under a host that answers one move at a time. Here the host first
takes the late names, so each fact on one move holds at the renamed state. -/
noncomputable section
namespace MoulinHelped
open MoulinMajority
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

/-- One move with tests, from the renamed state. -/
def stepL (μ : Mode G (Laws U)) (π : U.σ → ℕ → Broadcast G → Step) (x : Move G) (z : World G × U.σ) : PMF (x.Reply × World G × U.σ) :=
  stepP μ π x (z.1.late Task.plan x, z.2)
def worthL (μ : Mode G (Laws U)) (π : U.σ → ℕ → Broadcast G → Step) (pay : Pay U α) (A : Prog (Move G) Move.Reply α) (s : U.σ) : ℝ≥0∞ :=
  Hop.val (stepL μ π) (fun a z => pay a z.2) A (.empty, s)
variable (g : Oracles)
def playL (η : Hooks G X) (aim : Aim G) (pay : α → State G × Bool → ℝ≥0∞) (A : Prog (Move G) Move.Reply α) : ℝ≥0∞ :=
  worthL (modeOn g η aim) (tests g) pay A (GameState.init.2, false)
def upperL (last : α → State G → X Bool) (A : Adversary G α) : ℝ≥0∞ :=
  worthL (leftMode g) (tests g) (paid g last) (A ()) (GameState.init.2, false)
def afterL (A : Adversary G Unit) (E : State G → Prop) : ℝ≥0∞ :=
  worthL (leftMode g) (tests g) (payOn g E) (A ()) (GameState.init.2, false)
def HandsSplitL : Prop := ∀ (G : Setup) g (A : Adversary G Unit), G.Ok → afterL g A State.Split ≤ G.maxRuns / 2 ^ 336
def BriefsL : Prop := ∀ (G : Setup) (α : Type) g (pay : α → State G × Bool → ℝ≥0∞) A (M : ℕ), G.Ok → Fair pay → Law.Calls Move.isPeek A M →
  playL g leftHooks World.ideal pay A ≤ playL g briefHooks (Aim.unguarded World.ideal) pay A + (G.maxRuns / 2 ^ 169 + M / 2 ^ 183)
def TagsL : Prop := ∀ (G : Setup) (α : Type) g (pay : α → State G × Bool → ℝ≥0∞) A, G.Ok → Fair pay →
  playL g briefHooks (Aim.unguarded World.ideal) pay A ≤
    playL g (idealHooks fun _ => drawWideMask) (Aim.bare World.ideal) pay A + G.maxRuns / 2 ^ 337
def WidesL : Prop := ∀ (G : Setup) (α : Type) g (pay : α → State G × Bool → ℝ≥0∞) (A : Prog (Move G) Move.Reply α) s, G.Ok →
  worthL (bareMode g) (tests g) pay A s ≤
    .ofReal (Real.exp (G.maxKeys * 2 ^ (-89.29 : ℝ))) * worthL (midOn g (Aim.bare World.ideal)) (tests g) pay A s
def SumsL : Prop := ∀ (G : Setup) (α : Type) g (pay : α → State G × Bool → ℝ≥0∞) (A : Prog (Move G) Move.Reply α) s, G.Ok →
  worthL (midOn g (Aim.bare World.ideal)) (tests g) pay A s ≤
    .ofReal (Real.exp (G.maxBatches * 2 ^ (-76.4 : ℝ))) * worthL (midMode g) (tests g) pay A s
def LinksL : Prop := ∀ (G : Setup) g (A : Prog (Move G) Move.Reply Win), G.Ok →
  worthL (midMode g) (tests g) (lined g) A (GameState.init.2, false) ≤ worthL (simMode g) (tests g) (simPay g) A (GameState.init.2, [])
structure StepsL : Prop where (hands : HandsSplitL) (briefs : BriefsL) (tags : TagsL) (wides : WidesL) (sums : SumsL) (links : LinksL)
def SimulatedLate : Prop := ∀ (G : Setup) (A : Adversary G Win) (P : ℕ), G.Ok → (∀ i, Law.Calls Move.isPeek (A i) P) →
  (gameLate (adversaryWins true)).chance A ≤ P / 2 ^ 183 + (checkError G + samplerFactor G * (idealGame G.caps).chance ((simulatorLate G).run A))
end MoulinHelped
