import Quantum.Proof.Joint
import Quantum.Statement.Rules
import Common.Prog
import Common.Oracle
/-! # The steps of the proofs of ReprogramRule and ReprogramManyRule

The game ReprogramMany holds Reprogram as the case of one point a call, so all steps speak of ReprogramMany. The bounds are linear in the
chances and masses, with a free t, so that they pass through means. -/
noncomputable section
namespace Quantum.Reset
open Classical Common Joint
open scoped ENNReal
variable {X C D Y α : Type} {S : Regs}

abbrev Tr (S : Regs) (X D Y α : Type) := Tree S (ReprogramMany.Call X D) (ReprogramMany.Call.Reply Y) α
def isAsk : ReprogramMany.Call X D → Bool := (· matches .ask _)
def isSet : ReprogramMany.Call X D → Bool := (· matches .set _)
/-- The largest chance that a draw from p holds a point. -/
def top (p : PMF (List X × D)) : ℝ≥0∞ := ⨆ x, (p.map fun z => x ∈ z.1) True
variable [Fintype Y] [Nonempty Y]
/-- The mean, in world false, of the sum of top over the calls of set. -/
def masses : ReprogramMany.Player X D Y α → (X → Option Y) → ℝ≥0∞
  | .ret _, _ => 0
  | .draw p k, T => ∑' b, p b * masses (k b) T
  | .ask (.ask x) k, T => match T x with
    | some y => masses (k y) T
    | none => ∑' y, unif Y y * masses (k y) (Function.update T x (some y))
  | .ask (.set p) k, T => top p + ∑' z, p z * masses (k z) T
/-- The chance of the event E in world b. -/
def hit (b : Bool) (P : ReprogramMany.Player X D Y α) (E : α → Bool) : ℝ≥0∞ :=
  ∑' a, ReprogramMany.law b P (fun _ => none) a * if E a then 1 else 0
/-- The three bounds, for chances c, masses M, s points touched, and the classical steps K. -/
def Bounds (c : Bool → ℝ≥0∞) (M : ℝ≥0∞) (s : ℕ) (K : ReprogramMany.Player X D Y α) : Prop := ∀ (b : Bool) (t : ℝ), 0 < t →
  (∀ m : ℕ, Law.Calls isSet K m → c b ≤ c (!b) + .ofReal (m * t / 2) + s * M * .ofReal (1 / (2 * t) + 1 / 2)) ∧
  c b ≤ c (!b) + .ofReal t + s * M * .ofReal (1 / (4 * t) + 2) ∧
  ∀ (m : ℕ) (ε : ℝ≥0∞), ReprogramMany.Sets ε K m → c b ≤ .ofReal (1 + t) * (c (!b) + s * m * ε) + .ofReal (1 + 1 / t) * (s * m * ε)
/-- The bounds for each tree on points of type X. -/
def TreeOn (X : Type) : Prop := ∀ (D Y α : Type) [Fintype Y] [Nonempty Y] (S : Regs) (T : Tr S X D Y α) ψ (E : α → Bool) J q d N,
  mass ψ = 1 → T.Caps isAsk (Law.Plain isAsk · J) q d N →
  Bounds (fun b => hit b (T.shadow ψ) E) (masses (T.shadow ψ) fun _ => none) (J * q + N) T.skel

/-! ## Runs on joint states -/
/-- keep is world false, new is world true, and proj keeps the part of world true that reads no old value. -/
inductive Mode | keep | new | proj
def rd (h : C → Y) : (x : ReprogramMany.Call C D) → Option (x.Reply Y) | .ask c => some (h c) | .set _ => none
variable [Fintype C]
/-- The sum over leaves of φ times the squared norm, and over calls of set of w at the law and the state. -/
def run (mode : Mode) (φ : α → ℝ≥0∞) (w : PMF (List C × D) → State C Y S → ℝ≥0∞) : Tr S C D Y α → State C Y S → ℝ≥0∞
  | .ret a, Ψ => φ a * .ofReal (nrm Ψ)
  | .draw p k, Ψ => ∑' b, p b * run mode φ w (k b) Ψ
  | .ask (.ask c) k, Ψ => ∑ y, run mode φ w (k y) (cut c y Ψ)
  | .ask (.set p) k, Ψ => w p Ψ + ∑' z, p z * match mode with
    | .keep => run mode φ w (k z) Ψ
    | .new => (∑ u, run mode φ w (k z) fun h => Ψ (reset z.1.toFinset u h)) / Fintype.card (C → Y)
    | .proj => run mode φ w (k z) (Joint.avg z.1.toFinset Ψ)
  | .act _ op k, Ψ => ∑ o, run mode φ w (k o) fun h => (op o).mulVec (Ψ h)
  | .layer l f k, Ψ => run mode φ w k (lay rd l f Ψ)
def chance (b : Bool) (E : α → Bool) : Tr S C D Y α → State C Y S → ℝ≥0∞ :=
  run (if b then .new else .keep) (fun a => if E a then 1 else 0) fun _ _ => 0
def weight : Tr S C D Y α → State C Y S → ℝ≥0∞ := run .keep (fun _ => 0) fun p Ψ => top p * .ofReal (nrm Ψ)

/-- The shadow's chances and masses are those of the runs on joint states. -/
def Tied : Prop := ∀ (C D Y α : Type) [Fintype C] [Fintype Y] [Nonempty Y] (S : Regs) (T : Tr S C D Y α) ψ (E : α → Bool) J q d N,
  mass ψ = 1 → T.Caps isAsk (Law.Plain isAsk · J) q d N →
  (∀ b, hit b (T.shadow ψ) E = chance b E T fun _ => ψ) ∧ masses (T.shadow ψ) (fun _ => none) = weight T fun _ => ψ
/-- The bounds on joint states. -/
def Core : Prop := ∀ (C D Y α : Type) [Fintype C] [Fintype Y] [Nonempty Y] (S : Regs) (T : Tr S C D Y α) ψ (E : α → Bool) J q d N,
  mass ψ = 1 → T.Caps isAsk (Law.Plain isAsk · J) q d N →
  Bounds (fun b => chance b E T fun _ => ψ) (weight T fun _ => ψ) (J * q + N) T.skel
/-- Finite types of points serve for all types. -/
def Cells : Prop := (∀ (C : Type) [Fintype C], TreeOn C) → ∀ X, TreeOn X
/-- The rule on relays into ReprogramMany, with masses in the mean. -/
def MeanRule : Prop := Each Bool fun {_ R} o p j q _ h => ∀ (k n m : ℕ) (P : ℝ), 0 ≤ P → let s := j * k * q + (n + k * h)
  ∀ (X D Y : Type) [Fintype Y] [Nonempty Y] (W : Relay R (ReprogramMany.Call.Reply (X := X) (S := D) Y)),
    W.Fits o isAsk isAsk p k n → Law.Calls isSet (W.run p) m → masses (W.run p) (fun _ => none) ≤ .ofReal P →
    |ReprogramMany.chance false (W.run p) - ReprogramMany.chance true (W.run p)| ≤ min (√(m * s * P) + s * P / 2) (√(s * P) + 2 * s * P)
def Glue : Prop := Bridge → BridgeCounts → (∀ X, TreeOn X) → MeanRule ∧ ReprogramManyRule
def Embed : Prop := MeanRule → ReprogramRule
end Quantum.Reset
