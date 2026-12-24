import MoulinMajority.Sealed.Adaptive.Late.Statement
import MoulinMajority.Adaptive.Proof.Plan
/-! # The steps of the proof, with late names

The steps are those of `Adaptive/Proof/Plan`. Each host first takes the late names, so each fact on one move holds at the renamed state. The
static game that stands for a final set of fallen parties takes late names too. -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.Late
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {α τ : Type} (g : Oracles)

/-- The host h, which first takes the late names. -/
def lateOf (h : Falling G (Stand G × τ)) : Falling G (Stand G × τ) := fun x z => h x (z.1.late x, z.2)
/-- The value of the game on the final set C, with no flag and no split. -/
def realOnLate (C : Finset (Party G)) (A : Prog (Act G) Act.Reply Win) : ℝ≥0∞ :=
  Hop.val (flagged (lateOf (realHost g))) (fun o z => if z.2 = false ∧ ¬ z.1.1.Split ∧ z.1.1.fallen = C then realPay g o z.1.1 else 0) A ((.init, ()), false)
section
variable [Bad] (ρ : Task G → Plan) {U : Above G}
/-- One move of the static game with late names. -/
def stepLate (μ : Mode G (Laws U)) (x : Move G) (z : World G × U.σ) : PMF (x.Reply × World G × U.σ) := step ρ μ x (z.1.late ρ x, z.2)
def worthLate (μ : Mode G (Laws U)) (pay : Pay U α) (A : Prog (Move G) Move.Reply α) (s : U.σ) : ℝ≥0∞ :=
  Hop.val (stepLate ρ μ) (fun a z => pay a z.2) A (.empty, s)
def freeWorthLate (k : ℕ) (B : Prog (Move G) Move.Reply Win) : ℝ≥0∞ := worthLate Task.plan (freeMode g k) (freePay g) B (Held.init, ⟨[], []⟩, [])
end

/-! ## The steps -/
def EndsLate : Prop := ∀ (G : Setup) g (A : Attacker G Win), (fixed g ((gameFallsLate (Stand.wins true)).play A) true =
    Hop.val (lateOf (realHost g)) (fun o z => realPay g o z.1) (A ()) (.init, ())) ∧
  fixed g ((idealGame G.caps).play ((simulatorFallsLate G).run A)) true = Hop.val (lateOf (simHost g ∅)) (simWin g) (A ()) SimStand.init
def ChecksLate : Prop := ∀ (G : Setup) (α : Type) g (A : Prog (Act G) Act.Reply α), G.Fit →
  Hop.val (flagged (lateOf (realHost g))) (fun _ z => if z.2 = true ∧ z.1.1.Capped then 1 else 0) A ((.init, ()), false) ≤
    G.maxRuns * G.sets * .ofReal (2 ^ (-329.2 : ℝ))
def SplitsLate : Prop := ∀ (G : Setup) (α : Type) g (A : Prog (Act G) Act.Reply α), G.Fit →
  Hop.val (flagged (lateOf (realHost g))) (fun _ z => if z.2 = false ∧ z.1.1.Split ∧ z.1.1.Capped then 1 else 0) A ((.init, ()), false) ≤
    G.maxRuns * G.sets ^ 2 / 2 ^ 690
def WrapsLate : Prop := ∀ (G : Setup) g (C : Finset (Party G)) (A : Prog (Act G) Act.Reply Win), G.Fit → G.Bears C → letI := Bad.of C
  ∃ B : Prog (Move G) Move.Reply Win, realOnLate g C A ≤ worthLate Task.plan (heldMode g 0) (heldPay g) B Held.init ∧
    freeWorthLate g G.maxRuns B ≤ simOn g (lateOf (boxed g (Sim.late C))) (·.toFinset = C) A
section
variable [Bad]
def RedrawsLate : Prop := ∀ (G : Setup) g (B : Prog (Move G) Move.Reply Win), G.Ok → worthLate Task.plan (heldMode g 0) (heldPay g) B Held.init ≤
  worthLate Task.plan (heldMode g G.maxRuns) (heldPay g) B Held.init
def WidesLate : Prop := ∀ (G : Setup) g (B : Prog (Move G) Move.Reply Win), G.Ok → worthLate Task.plan (heldMode g G.maxRuns) (heldPay g) B Held.init ≤
  .ofReal (Real.exp (G.maxKeys * 2 ^ (-89.29 : ℝ))) * worthLate Task.plan (heldMid g World.ideal) (heldPay g) B Held.init
def SumsLate : Prop := ∀ (G : Setup) g (B : Prog (Move G) Move.Reply Win), G.Ok → worthLate Task.plan (heldMid g World.ideal) (heldPay g) B Held.init ≤
  .ofReal (Real.exp (G.maxBatches * 2 ^ (-76.4 : ℝ))) * worthLate Task.plan (heldMid g fun w => w.idealOn Task.blurred) (heldPay g) B Held.init
def LinksLate : Prop := ∀ (G : Setup) g (B : Prog (Move G) Move.Reply Win), G.Ok →
  worthLate Task.plan (heldMid g fun w => w.idealOn Task.blurred) (heldPay g) B Held.init ≤ freeWorthLate g 0 B
def HandsLate : Prop := ∀ (G : Setup) g (B : Prog (Move G) Move.Reply Win) k, G.Ok → freeWorthLate g k B ≤ freeWorthLate g (k + 1) B
end
def AheadLate : Prop := ∀ (G : Setup) g (C : Finset (Party G)) (A : Prog (Act G) Act.Reply Win), G.Fit → G.Bears C →
  simOn g (lateOf (boxed g (Sim.late C))) (·.toFinset = C) A ≤ simOn g (lateOf (simHost g C)) (·.toFinset = C) A
def MoreLate : Prop := ∀ (G : Setup) g (P : Finset (Party G)) j (A : Prog (Act G) Act.Reply Win), G.Fit → j ∉ P → G.Bears (insert j P) →
  simOn g (lateOf (simHost g (insert j P))) (Next P j) A ≤ simOn g (lateOf (simHost g P)) (Next P j) A
/-- The simulator forwards oracle calls. For each other move it makes at most 1,024 oracle calls and 32 other calls. -/
def ProfilesLate : Prop := ∀ G : Setup, (∃ ans, (simulatorFallsLate G).Reads Act.isOra Call.isOra (fun _ => ()) ans id) ∧
  ∃ Inv, (simulatorFallsLate G).Steps Act.isOra (Sum.elim Call.isOra fun _ => true) Inv 1024 ∧
    (simulatorFallsLate G).Steps Act.isOra (onBelow (!Call.isOra ·)) Inv 32
/-- A win on a new message is a win on a new μ, or two messages have one μ. -/
def ClashesLate : Prop := ∀ (G : Setup) (A : Attacker G Win) (v : Gains) (M : ℕ), v.Bounds Act.isOra A → Sends Act.isOra A M →
  (gameFallsLate (Stand.wins false)).chance A ≤ (gameFallsLate (Stand.wins true)).chance A + v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)
/-- The steps of the simulation, all together. -/
structure AllLate : Prop where
  (checks : ChecksLate) (splits : SplitsLate) (wraps : WrapsLate) (redraws : ∀ [Bad], RedrawsLate) (wides : ∀ [Bad], WidesLate)
  (sums : ∀ [Bad], SumsLate) (links : ∀ [Bad], LinksLate) (hands : ∀ [Bad], HandsLate) (ahead : AheadLate) (more : MoreLate)
end MoulinMajority.Adaptive.Late
