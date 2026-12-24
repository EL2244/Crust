-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.UpChain`.
import MoulinHelped.Adaptive.Static.Proof.Fast.UpHooks
import MoulinHelped.Adaptive.Static.Proof.KeyConsistency.AboveSpec
open Moulin.Proof.Box MoulinMajority MoulinMajority.IdealSigner
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
set_option exponentiation.threshold 400
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α : Type} (g : Oracles)

variable (G) in
def laterOn (η : Hooks G X) : Above G where
  σ := State G × Bool
  takes t j s := (s.1.share t j).isSome
  enter e s := (fixed g (State.enter η e s.1)).map fun r => (r.1, r.2, s.2)
  after x s := (fixed g (State.answer η x s.1)).map fun r => (r.1, r.2, s.2)
  lose s := (s.1, true)
  Lost s := s.2
def modeOn (η : Hooks G X) (aim : Aim G) : Mode G (Laws (laterOn G g η)) := mode' Task.plan (laterOn G g η) true aim G.maxRuns
def playOn (η : Hooks G X) (aim : Aim G) (pay : α → State G × Bool → ℝ≥0∞) (A : Prog (Move G) Move.Reply α) : ℝ≥0∞ :=
  worth Task.plan (modeOn g η aim) pay A (GameState.init.2, false)
def Aim.unguarded (aim : Aim G) : Aim G := fun w a κ => (aim w a κ).map a.transcript.task.unguarded
def Aim.untagged (aim : Aim G) : Aim G := fun w a κ => (aim w a κ).map a.transcript.task.untagged
def Aim.bare (aim : Aim G) : Aim G := aim.unguarded.untagged
abbrev leftHooks : Hooks G X := hooksOf (fun _ => drawWideMask) false State.padded
abbrev briefHooks : Hooks G X := hooksOf (fun _ => drawWideMask) false State.ideal
abbrev idealHooks (wide : Bool → X Vals) : Hooks G X := hooksOf wide true State.ideal
def leftMode : Mode G (Laws (later G g)) := mode' Task.plan (later G g) true World.ideal G.maxRuns
def bareMode := modeOn (G := G) g (idealHooks fun _ => drawWideMask) (Aim.bare World.ideal)

def wideVals (v : Fin 1301 → ℤ) : Vals := fun k => (nth v k : ℤ)
def midWide (h : Bool) : X Vals := if h then pure 0 else drawWideMask
abbrev midHooks : Hooks G X := idealHooks midWide
def midOn (aim : Aim G) : Mode G (Laws (laterOn G g midHooks)) := let U := laterOn G g midHooks; let μ := modeOn g midHooks aim
  { μ with firstCommit := fun w a κ => do
      let v ← μ.firstCommit w a κ; let u ← U.pick (each 1301 fun _ => gauss sW)
      pure (v + fun j => Pi.single .wideMask (if a.transcript.task matches .keygen _ ∧ a.transcript.task.IsLeader j then wideVals u else 0)) }
def midAim : Aim G := Aim.bare fun w => w.idealOn Task.blurred
def midMode : Mode G (Laws (laterOn G g midHooks)) := midOn g midAim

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

abbrev State.Torn (s : State G) : Prop := s.SplitShares
/-- The payoff: 0 if the run is lost or the shares are split, and otherwise the adversary's chance of winning. -/
def lined (o : Win) (s : State G × Bool) : ℝ≥0∞ := if s.2 ∨ s.1.Torn then 0 else fixed g (adversaryWins true o s.1) true
structure Fair (pay : α → State G × Bool → ℝ≥0∞) : Prop where
  most : ∀ a s, pay a s ≤ 1
  void : ∀ a s, s.2 ∨ s.1.Torn → pay a s = 0
  seen : ∀ a (s s' : State G) b, s'.seen = s.seen → pay a (s', b) = pay a (s, b)
def Briefs : Prop := ∀ (G : Setup) (α : Type) g (pay : α → State G × Bool → ℝ≥0∞) A, G.Ok → Fair pay →
  playOn g leftHooks World.ideal pay A ≤ playOn g briefHooks (Aim.unguarded World.ideal) pay A + G.maxRuns / 2 ^ 169
def Tags : Prop := ∀ (G : Setup) (α : Type) g (pay : α → State G × Bool → ℝ≥0∞) A, G.Ok → Fair pay →
  playOn g briefHooks (Aim.unguarded World.ideal) pay A ≤
    playOn g (idealHooks fun _ => drawWideMask) (Aim.bare World.ideal) pay A + G.maxRuns / 2 ^ 337
def Unrolls : Prop := ∀ (G : Setup) g (A : Adversary G Win), fixed g ((idealGame G.caps).play ((simulator G).run A)) true =
  worth Task.plan (simMode g) (simPay g) (A ()) (GameState.init.2, [])
def Cuts : Prop := ∀ (G : Setup) g, Fair (lined (G := G) g) ∧ ∀ A : Adversary G Win, upper g (adversaryWins true) A ≤
  afterEngine g (fun u => (fun _ => ()) <$> A u) State.Split + playOn g leftHooks World.ideal (lined g) (A ())
def Wides : Prop := ∀ (G : Setup) (α : Type) g (pay : α → State G × Bool → ℝ≥0∞) (A : Prog (Move G) Move.Reply α) s, G.Ok →
  worth Task.plan (bareMode g) pay A s ≤
    .ofReal (Real.exp (G.maxKeys * 2 ^ (-89.29 : ℝ))) * worth Task.plan (midOn g (Aim.bare World.ideal)) pay A s
def Sums : Prop := ∀ (G : Setup) (α : Type) g (pay : α → State G × Bool → ℝ≥0∞) (A : Prog (Move G) Move.Reply α) s, G.Ok →
  worth Task.plan (midOn g (Aim.bare World.ideal)) pay A s ≤ .ofReal (Real.exp (G.maxBatches * 2 ^ (-76.4 : ℝ))) * worth Task.plan (midMode g) pay A s
def Links : Prop := ∀ (G : Setup) g (A : Prog (Move G) Move.Reply Win), G.Ok →
  worth Task.plan (midMode g) (lined g) A (GameState.init.2, false) ≤ worth Task.plan (simMode g) (simPay g) A (GameState.init.2, [])
theorem parts_le (n : ℝ≥0∞) : n / 2 ^ 336 + (n / 2 ^ 337 + n / 2 ^ 169) ≤ n / 2 ^ 335 + n / 2 ^ 169 := by
  have half (k : ℕ) : n / 2 ^ (k + 1) + n / 2 ^ (k + 1) = n / 2 ^ k := by
    rw [pow_succ, div_eq_mul_inv, ENNReal.mul_inv (.inl (by simp)) (.inl (by simp)), ← mul_assoc, ← div_eq_mul_inv,
      ENNReal.add_halves, div_eq_mul_inv]
  rw [← add_assoc, ← half 335]
  exact add_le_add (add_le_add le_rfl (ENNReal.div_le_div_left (pow_le_pow_right₀ one_le_two (by decide)) _)) le_rfl
theorem upper_le (briefs : Briefs) (tags : Tags) (hands : HandsSplit) (unrolls : Unrolls) (cuts : Cuts) (wides : Wides)
    (sums : Sums) (links : Links) (G : Setup) (g) (A : Adversary G Win) (ok : G.Ok) : upper g (adversaryWins true) A ≤
    (G.maxRuns / 2 ^ 335 + G.maxRuns / 2 ^ 169) + .ofReal (samplerFactor G) * fixed g ((idealGame G.caps).play ((simulator G).run A)) true := by
  have mid : playOn g (idealHooks fun _ => drawWideMask) (Aim.bare World.ideal) (lined g) (A ()) ≤
      .ofReal (samplerFactor G) * fixed g ((idealGame G.caps).play ((simulator G).run A)) true := (wides G Win g _ _ _ ok).trans
    ((mul_le_mul_right ((sums G Win g _ _ _ ok).trans (mul_le_mul_right ((links G g _ ok).trans_eq (unrolls G g A).symm) _)) _).trans_eq
      (by rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; rfl))
  have fair := (cuts G g).1
  refine ((cuts G g).2 A).trans ((add_le_add (hands G g _ ok) ((briefs G Win g _ (A ()) ok fair).trans
    (add_le_add ((tags G Win g _ _ ok fair).trans (add_le_add mid le_rfl)) le_rfl))).trans ?_)
  rw [add_assoc, add_comm (_ * _), ← add_assoc]
  exact add_le_add (parts_le G.maxRuns) le_rfl
end MoulinHelped.Adaptive
