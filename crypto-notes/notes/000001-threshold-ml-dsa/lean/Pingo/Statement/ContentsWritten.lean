import Pingo.Statement.Contents
import Pingo.Statement.Written

/-! # Pingo: forgery counted at complete contents, with the tilted draw written out

The claims of `Statement/Looped` and `Statement/Written` for the chances of `Statement/Contents`. As there, each claim is written for any
chance, and the base chance gives the base claim word for word. `StockLooped` and `LoopedInNumbers` have no form here. -/
noncomputable section
namespace Pingo.Contents
open Finset Real
open Common Common.Threshold Coin JointTest Looped

section Forms
variable (φ : Chance) (ψ : WholeChance)
def ToKeyOnlyLoopedAt : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (deal : PMF (Dealt Γ × Pair)) (pass : Dealt Γ × Pair → Prop) (R Z t α α' : ℝ) (A : Adversary (scheme Γ) (Forgery (types Γ)))
  (N : Budget) (L k n : ℕ), Γ.Proper C h (given deal pass) → (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → N.Holds A →
  2 ≤ α → α ≤ 2 ^ 12 → 2 ≤ α' → α' ≤ 2 ^ 28 → 0 < L → 1 ≤ Z → 0 ≤ t → Scores.Lacks Γ C Z → Scores.Tails Γ C t → Deep Γ.row k → 0 < n →
  ∀ x, keyOnly (deal.map fun d => (h.seen d.1, d.2)) (forgerLooped C h some A N L k n) ≤ x →
  φ Γ C A ≤ N.bound Γ.row R (Z * price k n) t α α' L x
def SizedLoopedAt : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (deal : PMF (Dealt Γ × Pair)) (pass : Dealt Γ × Pair → Prop) (R : ℝ) (A : Adversary (scheme Γ) (Forgery (types Γ))) (N : Budget)
  (k n : ℕ), Γ.Proper C h (given deal pass) → Scores.Rotations Γ.tw (1 + 2 ^ (-21.5 : ℝ)) (2 ^ (-169.9 : ℝ)) →
  (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → N.Holds A → Ample Γ.row k n →
  ∀ y, keyOnly (deal.map fun d => (h.seen d.1, d.2)) (forgerLooped C h some A N (2 ^ 18) k n) ≤ y →
  N.Figures Γ.row R (φ Γ C A) y
def WholeLoopedAt : Prop := ∀ (Γ : Family) (κ : Arith Γ) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (deal : PMF (Dealt Γ × Pair)) (pass : Dealt Γ × Pair → Prop) (R : ℝ) (A : Adversary (whole κ) (Forgery (types Γ))) (N : Budget)
  (k n : ℕ), Γ.Proper C h (given deal pass) → Scores.Rotations Γ.tw (1 + 2 ^ (-21.5 : ℝ)) (2 ^ (-169.9 : ℝ)) → κ.Fit →
  (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → N.Covers A → Ample Γ.row k n →
  ∀ y, keyOnly (deal.map fun d => (h.seen d.1, d.2)) (forgerLooped C h some (relay C A) N.relayed (2 ^ 18) k n) ≤ y →
  N.relayed.Figures Γ.row R (ψ Γ κ C A - 1 / 2 ^ 122) y
def RampLoopedAt : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (shape : Shape) (C U : Finset (Fin ρ.N))
  (some : 0 < ρ.active) (R : ℝ) (N : Budget) (k n : ℕ), let K := rampOf ρ
  Ample ρ k n → ρ.key = .ramp → C ⊆ U → #U = ρ.f → ((K.deal ρ shape).toOuterMeasure {d | AllPass ρ d}).toReal * R = 1 →
  let Γ := design ρ h Scores.printed Pair ((given (K.deal ρ shape) (AllPass ρ)).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := forgerLooped C (K.handed shape U C) some (relay C A) N.relayed (2 ^ 18) k n
  N.relayed.Figures ρ R (ψ Γ κ C A - 1 / 2 ^ 122) ((1 + 2⁻¹ ^ 200) * (mlweR 7.2 1.475 (K.rounded U (7.2, 1.475) (accepting B)) +
    World.rom.stmsis65 (solving ((K.deal ρ shape).map fun d => K.seen U d.1) B)))
def ContinuousLoopedAt : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (shape : Shape) (C U : Finset (Fin ρ.N))
  (a : ℝ × ℝ) (some : 0 < ρ.active) (R : ℝ) (N : Budget) (k n : ℕ), let K := rampOf ρ
  Ample ρ k n → ρ.key = .ramp → C ⊆ U → #U = ρ.f → 0 < a.1 → a.1 ≤ 7.2 → 0 < a.2 → a.2 ≤ 1.475 →
  ((K.deal ρ shape).toOuterMeasure {d | AllPass ρ d}).toReal * R = 1 →
  let Γ := design ρ h Scores.printed Pair ((given (K.deal ρ shape) (AllPass ρ)).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := forgerLooped C (K.handed shape U C) some (relay C A) N.relayed (2 ^ 18) k n
  N.relayed.Figures ρ R (ψ Γ κ C A - 1 / 2 ^ 122) ((1 + 2⁻¹ ^ 14) * (mlweC a (normalForm (K.rounded U a (accepting B))) +
    World.rom.stmsis65 (solving ((K.deal ρ shape).map fun d => K.seen U d.1) B)))
def StockLoopedSizedAt : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (K : Pieces ρ.N) (C : Finset (Fin ρ.N))
  (x : K.ι) (some : 0 < ρ.active) (R : ℝ) (N : Budget) (k n : ℕ),
  Ample ρ k n → #C ≤ ρ.f → (∀ u A, #A = ρ.active → (A ∩ K.holders u).Nonempty) → Disjoint (K.holders x) C →
  (K.deal.toOuterMeasure {d | AllPass ρ d}).toReal * R = 1 →
  let Γ := design ρ h Scores.printed Unit ((given K.deal (AllPass ρ)).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := forgerLooped C (ownParts Γ C ()) some (relay C A) N.relayed (2 ^ 18) k n
  N.relayed.Figures ρ R (ψ Γ κ C A - 1 / 2 ^ 122) (World.rom.mlwe65 (planting K C x (accepting B)) +
    World.rom.stmsis65 (solving (K.deal.map fun d => (ownParts Γ C ()).seen d.1) B))
end Forms

/-- **Forgery reduces to key-only forgery, with the loop.** -/
def ToKeyOnlyLooped : Prop := ToKeyOnlyLoopedAt forgery
/-- **In numbers, for all strings that meet the lemma on rotations.** -/
def SizedLooped : Prop := SizedLoopedAt forgery
/-- **The same for the protocol with its engine.** -/
def WholeLooped : Prop := WholeLoopedAt wholeForgery
/-- **On the ten rows on a ramp, against MLWE with a rounded secret.** -/
def RampLooped : Prop := RampLoopedAt wholeForgery
/-- **The same rows against MLWE with continuous errors.** -/
def ContinuousLooped : Prop := ContinuousLoopedAt wholeForgery
/-- **Under a key of stock pieces.** -/
def StockLoopedSized : Prop := StockLoopedSizedAt wholeForgery
end Pingo.Contents
