import Graupel.Adaptive.Keygen.Proof.RoundsBack.Plan
/-! # Exact draws in the later rounds: the two steps -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Prime
open Classical Finset Function Common Common.Threshold
open Common.Channels (win)
open Graupel.Keygen.Whole (Names honest)
open Graupel.Keygen.Links (Tools Hosting)
open Wire (Spare Notes noting)
open scoped ENNReal
variable {Λ : Tools} (T N : ℕ) (h : Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (c : Count)

abbrev Lone := (Bool × Plays.Lone T N F) × Answers
/-- The game with one party over the oracles, and the tables above it. -/
def single : Hosting (Tamper.Named (Solo.Call.Ans T N F) Names) (Lone T N F) := under (ro dist) ((solo T N h F c).ideal N (others N h))
def both : Hosting (Two (Tamper.Named (Solo.Call.Ans T N F) Names) (Wire.Note.Ans Λ)) (Notes Λ × Lone T N F) :=
  under (single T N h F c) fun | .inl x, t => (·, t) <$> call x | .inr x, t => noting Λ x t
def verdict (f : Forgery types) (C : Finset Party) (u : Lone T N F) : ℝ≥0∞ :=
  win (ro dist) ((solo T N h F c).last (kept N h C f) u.1.2 : Keygen.Code Prop) u.2
abbrev Layer (Λ : Tools) := (x : Asked Λ T N F) → Wire.Desk Λ → Wire.Under T N F Λ (x.Ans × Wire.Desk Λ)
/-- The chance that the layer L wins from the first state b. -/
def worth (L : Layer T N F Λ) (A : Wire.Adversary Λ T N F) (b : Plays.Lone T N F) : ℝ≥0∞ :=
  mean (lawWith (under (both T N h F c) L) (A ()) (.start Λ, fun _ => none, (false, b), fun _ => none)) fun r =>
    verdict T N h F c r.1 r.2.1.fallen r.2.2.2
/-- The layer of Wired, with the cells of coins written first. -/
def writing (e : Spare) (y : Tapes) : Layer T N F Λ := fun x k => do
  match x with
  | .inl (.order i o) => if i ∈ honest N k.fallen ∧ i ≠ h then primed y k i o
  | _ => pure ()
  Wire.serving Λ T N h loads F e false x k
/-- The same, where the parties take the draws of y. -/
def taking (e : Spare) (y : Tapes) : Layer T N F Λ := fun x k => do
  let r ← writing T N h loads F e y x k
  pure (match x, r with
    | .inl (.order i _), (some m, k') => if i = h then (some m, k') else
      let z := exacted T (y i).1 (k'.seats i) m; (some z.2, { k' with seats := update k'.seats i z.1 })
    | _, r => r)
/-- Coins with the draws that they give. -/
def fitted (ω : Party → Keygen.Links.Coins × Keygen.Links.Coins) : Tapes := fun i => (drawn (ω i), ω i)
/-- Uniform coins that are written first change nothing. -/
def Writes : Prop := ∀ Λ T N h loads (E : Evaluator) (F : Primitives E) c (A : Wire.Adversary Λ T N F) e b, Plays.Fit T N h →
  worth T N h F c (Wire.serving Λ T N h loads F e false) A b ≤ mean (unif _) fun ω => worth T N h F c (writing T N h loads F e (fitted ω)) A b
/-- The parties hold these draws already. -/
def Takes : Prop := ∀ Λ T N h loads (E : Evaluator) (F : Primitives E) c (A : Wire.Adversary Λ T N F) e ω b, Plays.Fit T N h →
  worth T N h F c (writing T N h loads F e (fitted ω)) A b ≤ worth T N h F c (taking T N h loads F e (fitted ω)) A b
/-- Shares that no honest party holds are not read. -/
def Spreads : Prop := ∀ Λ T N h loads (E : Evaluator) (F : Primitives E) c (A : Wire.Adversary Λ T N F) e y, Plays.Fit T N h →
  ∀ b ∈ (Plays.Lone.law T N F).support,
  worth T N h F c (taking T N h loads F e y) A b ≤ worth T N h F c (priming T N loads F Λ h e y) A b
end Graupel.Adaptive.Keygen.RoundsBack.Prime
