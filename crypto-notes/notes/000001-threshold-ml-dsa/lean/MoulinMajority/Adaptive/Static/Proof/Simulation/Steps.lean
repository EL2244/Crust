-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.Steps`.
import MoulinMajority.Adaptive.Static.Proof.KeyConsistency.AboveSpec
import MoulinMajority.Adaptive.Static.Proof.Simulation.Plan
open Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α : Type} (g : Oracles)

variable (G) in
def laterOn (wide : Bool → X Vals) : Above G where
  σ := State G × Bool
  takes t j s := (s.1.share t j).isSome
  enter e s := (fixed g (State.enter (plainHooks wide) e s.1)).map fun r => (r.1, r.2, s.2)
  after x s := (fixed g (State.answer (plainHooks wide) x s.1)).map fun r => (r.1, r.2, s.2)
  lose s := (s.1, true)
  Lost s := s.2
theorem later_eq : later G g = laterOn G g fun _ => drawWideMask := rfl
def wideVals (v : Fin 1301 → ℤ) : Vals := fun k => (nth v k : ℤ)
def midWide (h : Bool) : X Vals := if h then pure 0 else drawWideMask
def leftMode : Mode G (Laws (later G g)) := mode' Task.plan (later G g) true World.ideal G.maxRuns
def midOn (aim : Aim G) : Mode G (Laws (laterOn G g midWide)) := let U := laterOn G g midWide; let μ := mode' Task.plan U true aim G.maxRuns
  { μ with firstCommit := fun w a κ => do
      let v ← μ.firstCommit w a κ; let u ← U.pick (each 1301 fun _ => gauss sW)
      pure (v + fun j => Pi.single .wideMask (if a.transcript.task matches .keygen _ ∧ a.transcript.task.IsLeader j then wideVals u else 0)) }
def midMode : Mode G (Laws (laterOn G g midWide)) := midOn g fun w => w.idealOn Task.blurred

variable (G) in
def onBox (p : OverIdeal α) (l : List KeyState) : PMF (α × List KeyState) :=
  fixed g (p.serve (IdealSigner.answer G.caps (IdealSigner.step G.caps)) l)
variable (G) in
def onSign : Above G where
  σ := State G × List KeyState
  takes t j s := (s.1.share t j).isSome
  enter e s := (onBox G g (State.enter Sim.hooks e s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
  after x s := (onBox G g (State.answer Sim.hooks x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
  lose := id
  Lost _ := False
def simMode : Mode G (Laws (onSign G g)) := { mode' Task.plan (onSign G g) false World.ideal 0 with
  firstCommit := fun w a κ s => (onBox G g (Sim.firstCommit w a κ) s.2).map fun r => (r.1, s.1, r.2) }
def simPay : Pay (onSign G g) Win := fun o s => avg (onBox G g (Sim.last o s.1) s.2) fun r => fixed g (verdict r.1 r.2) true

/-- The payoff: 0 if the run is lost or the shares are split, and otherwise the adversary's chance of winning. -/
def lined (o : Win) (s : State G × Bool) : ℝ≥0∞ := if s.2 ∨ s.1.Split then 0 else fixed g (adversaryWins true o s.1) true
def Unrolls : Prop := ∀ (G : Setup) g (A : Adversary G Win), fixed g ((idealGame G.caps).play ((simulator G).run A)) true =
  worth Task.plan (simMode g) (simPay g) (A ()) (GameState.init.2, [])
def Cuts : Prop := ∀ (G : Setup) g (A : Adversary G Win), upper g (adversaryWins true) A ≤
  afterEngine g (fun u => (fun _ => ()) <$> A u) State.Split + worth Task.plan (leftMode g) (lined g) (A ()) (GameState.init.2, false)
def Wides : Prop := ∀ (G : Setup) (α : Type) g (pay : α → State G × Bool → ℝ≥0∞) (A : Prog (Move G) Move.Reply α) s, G.Ok →
  worth Task.plan (leftMode g) pay A s ≤ .ofReal (Real.exp (G.maxKeys * 2 ^ (-89.29 : ℝ))) * worth Task.plan (midOn g World.ideal) pay A s
def Sums : Prop := ∀ (G : Setup) (α : Type) g (pay : α → State G × Bool → ℝ≥0∞) (A : Prog (Move G) Move.Reply α) s, G.Ok →
  worth Task.plan (midOn g World.ideal) pay A s ≤ .ofReal (Real.exp (G.maxBatches * 2 ^ (-76.4 : ℝ))) * worth Task.plan (midMode g) pay A s
def Links : Prop := ∀ (G : Setup) g (A : Prog (Move G) Move.Reply Win), G.Ok →
  worth Task.plan (midMode g) (lined g) A (GameState.init.2, false) ≤ worth Task.plan (simMode g) (simPay g) A (GameState.init.2, [])
theorem upper_of (unrolls : Unrolls) (cuts : Cuts) (hands : HandsSplit) (wides : Wides) (sums : Sums) (links : Links) : Simulation :=
  fun G g A ok => (cuts G g A).trans (add_le_add (hands G g _ ok) ((wides G Win g _ _ _ ok).trans
    ((mul_le_mul_right ((sums G Win g _ _ _ ok).trans (mul_le_mul_right ((links G g _ ok).trans_eq (unrolls G g A).symm) _)) _).trans_eq
      (by rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; rfl))))
end MoulinMajority.Adaptive
