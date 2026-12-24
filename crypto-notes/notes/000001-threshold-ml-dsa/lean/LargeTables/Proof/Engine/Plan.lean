import LargeTables.Proof.Engine.Events
import Common.Tools.StatDist

/-! The steps of the proof of Realizes. -/
noncomputable section
namespace LargeTables.Engine
open Finset Function Classical Common SeedEngine Setting
open scoped ENNReal

/-- The premises of the theorem. -/
structure Given (G : Setting) (C C' : Finset G.H) (X : G.Profile) (η : ℝ) : Prop where
  ok : G.Ok
  sub : C ⊆ C'
  card : #C' = G.f
  profile : X.Ok C' η
  pos : 0 ≤ η
variable {G : Setting} (C C' : Finset G.H) (X : G.Profile)
/-- The mean of φ over a run of the public program in a world. -/
def avg (fake moved : Bool) {α : Type} (A : Prog G.Call (Call.Ans G) α) (φ : Omega G → α → Pub G → Log G → ℝ≥0∞) : ℝ≥0∞ :=
  mean ((world C C' fake moved).run (looks C C' X A)) fun r => φ r.1 r.2.1.1 r.2.1.2 r.2.2
/-- The same in any world. -/
def avgOn (W : Peeks.World (Peek.Ans (G := G)) (Omega G)) {α : Type} (A : Prog G.Call (Call.Ans G) α) (φ : Omega G → α → Pub G → Log G → ℝ≥0∞) : ℝ≥0∞ :=
  mean (W.run (looks C C' X A)) fun r => φ r.1 r.2.1.1 r.2.1.2 r.2.2
/-- A claim under the premises. -/
def Under (K : (G : Setting) → (C C' : Finset G.H) → G.Profile → ℝ → Prop) : Prop := ∀ G C C' X η, Given G C C' X η → K G C C' X η
/-- A bound on the chance of an event in a world, for all environments with counts. -/
def Rare (fake moved : Bool) (E : (G : Setting) → (C C' : Finset G.H) → Omega G → Pub G → Log G → Prop) (b : Setting → Setting.Counts → ℝ → ℝ≥0∞) : Prop :=
  Under fun G C C' X η => ∀ (α : Type) (A : Prog G.Call (Call.Ans G) α) (N : Setting.Counts), N.Bound A →
    avg C C' X fake moved A (fun ω _ z τ => ind (E G C C' ω z τ)) ≤ b G N η

/-- Where a peek stands: a test opens a call, and a message ends one. -/
def Stands (τ : Log G) : Peek G → Prop
  | .test j p S e => ∃ z n, Reach C C' X z τ ∧ z.runs j n = some (p, .live) ∧ S = z.snap p ∧ Due p.L j e
  | .send j p S => ∀ r, ∃ z n, Reach C C' X z (τ ++ [⟨.send j p S, r⟩]) ∧ z.runs j n = some (p, .live) ∧ S = z.snap p
  | _ => True
/-- All runs end in a state and log of Reach. -/
def StepReach : Prop := ∀ (G : Setting) (C C' : Finset G.H) (X : G.Profile) (α : Type) (A : Prog G.Call (Call.Ans G) α),
  Peeks.Ends (fun a τ => Reach C C' X a.2 τ) (looks C C' X A) [] ∧ Peeks.Asks (Stands C C' X) (looks C C' X A) []
def StepFacts : Prop := Under fun _ C C' X _ => ∀ z τ, Reach C C' X z τ → ¬ z.clash → Facts C X z τ
def StepReal : Prop := Under fun G C C' X _ => ∀ (α : Type) (A : Prog G.Call (Call.Ans G) α) (g : α → ℝ≥0∞),
  mean ((real C C' X).law A) g = avg C C' X false false A fun _ a _ _ => g a
def StepIdeal : Prop := Under fun G C C' X _ => ∀ (α : Type) (A : Prog G.Call (Call.Ans G) α) (g : α → ℝ≥0∞),
  avg C C' X true false A (fun ω a z τ => ind (z.Good ∧ Sound C C' true ω τ) * g a) ≤ mean ((func C C' X).law (simulated C C' X A)) g
/-- The move of Blind changes no mass off Stuck. -/
def StepMove : Prop := Under fun _ C C' X _ => ∀ fake z τ, Reach C C' X z τ → z.Good →
  (world C C' fake false).mass (fun ω => ind (Sound C C' fake ω τ ∧ ¬ Stuck C C' fake ω τ)) τ =
    (world C C' fake true).mass (fun ω => ind (Sound C C' fake ω τ ∧ ¬ Stuck C C' fake ω τ)) τ
/-- The second move changes no mass off Drop. -/
def StepWiden : Prop := Under fun _ C C' X _ => ∀ fake z τ, Reach C C' X z τ → z.Good →
  (world C C' fake true).mass (fun ω => ind (Sound C C' fake ω τ ∧ ¬ Drop C C' fake ω τ)) τ =
    (wide C C' fake).mass (fun ω => ind (Sound C C' fake ω τ ∧ ¬ Drop C C' fake ω τ)) τ
def StepDrop : Prop := Under fun G C C' X _ => ∀ fake W (α : Type) (A : Prog G.Call (Call.Ans G) α) (N : Setting.Counts), N.Bound A →
  avgOn C C' X W A (fun ω _ z τ => ind (z.Good ∧ Drop C C' fake ω τ)) ≤ N.calls * .ofReal (14 * G.spare)
/-- From real values to the simulator's own. -/
def StepSwap : Prop := Under fun _ C C' X _ => ∀ z τ, Reach C C' X z τ → z.Good →
  (wide C C' false).mass (fun ω => ind (Sound C C' false ω τ)) τ ≤ (wide C C' true).mass (fun ω => ind (Sound C C' true ω τ)) τ
/-- Off the lucky events a good log is sound. -/
def StepSound : Prop := Under fun _ C C' X _ => ∀ z τ ω, Reach C C' X z τ → z.Good → (world C C' false true).weight ω τ ≠ 0 →
  ¬ Lucky C C' false ω z → ¬ Has (LastHit C C' false ω) τ → Sound C C' false ω τ
/-- Stuck falls under one of two events. -/
def StepStuck : Prop := Under fun _ C C' X _ => ∀ fake z τ ω, Reach C C' X z τ → z.Good → (world C C' fake true).weight ω τ ≠ 0 →
  Sound C C' fake ω τ → Stuck C C' fake ω τ → Has (OpenHit C C' fake ω) τ ∨ Has (BlindHit C C' fake ω) τ
def StepClash : Prop := Rare false true (fun _ _ _ _ z _ => z.clash) fun G N _ => 3 * (N.all G : ℝ≥0∞) ^ 2 / Fintype.card G.Dg
def StepEarly : Prop := Rare false true (fun _ _ _ _ z _ => z.early ∧ ¬ z.clash) fun G N _ => N.calls / Fintype.card G.Mac
def StepForged : Prop := Rare false true (fun _ _ _ _ z _ => z.forged ∧ ¬ z.clash ∧ ¬ z.early) fun G N _ => N.steps / Fintype.card G.Mac
def StepLucky : Prop := Rare false true (fun _ C C' ω z _ => z.Good ∧ Lucky C C' false ω z) fun _ N η => N.calls * .ofReal (14 * η)
def StepOpen : Prop := ∀ fake, Rare fake true (fun _ C C' ω _ τ => Has (OpenHit C C' fake ω) τ) fun _ N η => N.names * .ofReal η
def StepBlind : Prop := ∀ fake, Rare fake true (fun _ C C' ω _ τ => Has (BlindHit C C' fake ω) τ) fun _ N η => N.names * .ofReal η
def StepLast : Prop := Rare false true (fun _ C C' ω _ τ => Has (LastHit C C' false ω) τ) fun _ N η => N.names * .ofReal η
/-- Marked peeks number at most the names, on each path. -/
def StepNames : Prop := Under fun G C C' X _ => ∀ (α : Type) (A : Prog G.Call (Call.Ans G) α) (N : Setting.Counts), N.Bound A →
  ∀ E ∈ [FirstOpen C, LastBlind C, FirstLast], Peeks.Ends (fun _ τ => Peeks.total (fun _ q => ind (E q)) τ ≤ N.names) (looks C C' X A) []

end LargeTables.Engine
