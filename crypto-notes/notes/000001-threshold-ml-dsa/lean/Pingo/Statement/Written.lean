import Pingo.Statement.Sized
import Pingo.Statement.Looped
import Pingo.Statement.Continuous

/-! # Pingo: forgery in numbers, with the tilted draw written out

The claims of `Statement/Sized` name the forger whose tilted draw is one step. The claims here name the forger of `Statement/Looped`,
whose tilted draw is a loop of trials with a cap. The figures and the caps on counts are the same, and no premise on the lack or the
tail is left. Forgery counts at approval here, and `Statement/ContentsWritten` counts at complete contents.

The loop is fixed by its depth `k` and its cap `n`. The claims hold from the listed depth of the row on, and from `64 M` trials on,
for `M = 2^k + 1` (`Ample`). The depth 14 with 1,048,640 trials serves each row. The price of such a loop is at most `1 + 1.26 · 2⁻⁹⁰`
for each attempt, which adds less than `5 · 10⁻⁶` to the mass of the lack at `2⁷²` attempts. The sum stays within the figure of the row
(`LoopedLack`).

An attempt takes between `M/Z` and `M` trials in the mean (`KeptRate`). They call no hash, so no count holds them, and the figures do
not price their work. By hand it is `2¹⁰⁰` to `2¹¹²` products of integers for `2⁷²` attempts at the listed depths, whatever `q` is, and more at
larger depths. So the loss in bits is the whole loss only for forgers that work more than this.
The calls of the forger are bounded in the claim `LoopedCalls` of `Statement/Looped`, and in `Statement/Solvers` for the protocol with its engine. The honest
total in a trial is a sum of exact draws, each one step. The factor `R` stays free, and the other limits in `Statement` apply. -/
noncomputable section
namespace Pingo
open Finset Real
open Common Common.Threshold Coin JointTest Looped

/-- The row is one of the sixteen, the depth `k` is at least its listed depth, and the cap `n` is at least `64 M` trials. -/
def Looped.Ample (ρ : Row) (k n : ℕ) : Prop := (∃ d ≤ k, (ρ, d) ∈ rows.zip depths) ∧ 64 * (2 ^ k + 1) ≤ n

/-- **The lack with the price of the loop.** At `2⁷²` attempts it stays within the figure of the row, as in `Bound.RowLack`. -/
def LoopedLack : Prop := ∀ x ∈ Bound.lines, ∀ k n, 64 * (2 ^ k + 1) ≤ n → price k n ≤ 1 + 1.26 * 2⁻¹ ^ 90 ∧
  2 ^ 72 * ((Scores.rowZ x.1 + 2⁻¹ ^ 118) * price k n - 1) ≤ (x.2.lack3 + 0.5) / 1000

/-- **A trial is kept with a chance between `1/M` and `Z/M`.** -/
def KeptRate : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (Z : ℝ) (k : ℕ), Γ.row ∈ rows → 1 ≤ Z → Scores.Lacks Γ C Z →
  ∀ A e c, Fit c → (2 ^ k + 1) * ∑' x, trial C A e c k (some x) ∈ Set.Icc 1 (ENNReal.ofReal Z)

/-- **For all strings that meet the lemma on rotations**, and each bound `y` on key-only forgery by the forger with the loop. -/
def SizedLooped : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (deal : PMF (Dealt Γ × Pair)) (pass : Dealt Γ × Pair → Prop) (R : ℝ) (A : Adversary (scheme Γ) (Forgery (types Γ))) (N : Budget)
  (k n : ℕ), Γ.Proper C h (given deal pass) → Scores.Rotations Γ.tw (1 + 2 ^ (-21.5 : ℝ)) (2 ^ (-169.9 : ℝ)) →
  (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → N.Holds A → Ample Γ.row k n →
  ∀ y, keyOnly (deal.map fun d => (h.seen d.1, d.2)) (forgerLooped C h some A N (2 ^ 18) k n) ≤ y →
  N.Figures Γ.row R (forgery Γ C A) y

/-- **The same for the protocol with its engine**, which adds `2⁻¹²²`. -/
def WholeLooped : Prop := ∀ (Γ : Family) (κ : Arith Γ) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (deal : PMF (Dealt Γ × Pair)) (pass : Dealt Γ × Pair → Prop) (R : ℝ) (A : Adversary (whole κ) (Forgery (types Γ))) (N : Budget)
  (k n : ℕ), Γ.Proper C h (given deal pass) → Scores.Rotations Γ.tw (1 + 2 ^ (-21.5 : ℝ)) (2 ^ (-169.9 : ℝ)) → κ.Fit →
  (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → N.Covers A → Ample Γ.row k n →
  ∀ y, keyOnly (deal.map fun d => (h.seen d.1, d.2)) (forgerLooped C h some (relay C A) N.relayed (2 ^ 18) k n) ≤ y →
  N.relayed.Figures Γ.row R (κ.forgery C A - 1 / 2 ^ 122) y

/-- **On the ten rows on a ramp**, with the engine and the printed program for rotations, against MLWE with a rounded secret of widths
7.2 and 1.475 and ML-DSA-65's SelfTargetMSIS. -/
def RampLooped : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (shape : Shape) (C U : Finset (Fin ρ.N))
  (some : 0 < ρ.active) (R : ℝ) (N : Budget) (k n : ℕ), let K := rampOf ρ
  Ample ρ k n → ρ.key = .ramp → C ⊆ U → #U = ρ.f → ((K.deal ρ shape).toOuterMeasure {d | AllPass ρ d}).toReal * R = 1 →
  let Γ := design ρ h Scores.printed Pair ((given (K.deal ρ shape) (AllPass ρ)).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := forgerLooped C (K.handed shape U C) some (relay C A) N.relayed (2 ^ 18) k n
  N.relayed.Figures ρ R (κ.forgery C A - 1 / 2 ^ 122) ((1 + 2⁻¹ ^ 200) * (mlweR 7.2 1.475 (K.rounded U (7.2, 1.475) (accepting B)) +
    World.rom.stmsis65 (solving ((K.deal ρ shape).map fun d => K.seen U d.1) B)))

/-- **The same rows against MLWE with continuous errors**, at widths up to 7.2 and 1.475. -/
def ContinuousLooped : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (shape : Shape) (C U : Finset (Fin ρ.N))
  (a : ℝ × ℝ) (some : 0 < ρ.active) (R : ℝ) (N : Budget) (k n : ℕ), let K := rampOf ρ
  Ample ρ k n → ρ.key = .ramp → C ⊆ U → #U = ρ.f → 0 < a.1 → a.1 ≤ 7.2 → 0 < a.2 → a.2 ≤ 1.475 →
  ((K.deal ρ shape).toOuterMeasure {d | AllPass ρ d}).toReal * R = 1 →
  let Γ := design ρ h Scores.printed Pair ((given (K.deal ρ shape) (AllPass ρ)).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := forgerLooped C (K.handed shape U C) some (relay C A) N.relayed (2 ^ 18) k n
  N.relayed.Figures ρ R (κ.forgery C A - 1 / 2 ^ 122) ((1 + 2⁻¹ ^ 14) * (mlweC a (normalForm (K.rounded U a (accepting B))) +
    World.rom.stmsis65 (solving ((K.deal ρ shape).map fun d => K.seen U d.1) B)))

/-- **Under a key of stock pieces**, with the engine and the printed program for rotations, against the two problems of ML-DSA-65. -/
def StockLoopedSized : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (K : Pieces ρ.N) (C : Finset (Fin ρ.N))
  (x : K.ι) (some : 0 < ρ.active) (R : ℝ) (N : Budget) (k n : ℕ),
  Ample ρ k n → #C ≤ ρ.f → (∀ u A, #A = ρ.active → (A ∩ K.holders u).Nonempty) → Disjoint (K.holders x) C →
  (K.deal.toOuterMeasure {d | AllPass ρ d}).toReal * R = 1 →
  let Γ := design ρ h Scores.printed Unit ((given K.deal (AllPass ρ)).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := forgerLooped C (ownParts Γ C ()) some (relay C A) N.relayed (2 ^ 18) k n
  N.relayed.Figures ρ R (κ.forgery C A - 1 / 2 ^ 122) (World.rom.mlwe65 (planting K C x (accepting B)) +
    World.rom.stmsis65 (solving (K.deal.map fun d => (ownParts Γ C ()).seen d.1) B))
end Pingo
