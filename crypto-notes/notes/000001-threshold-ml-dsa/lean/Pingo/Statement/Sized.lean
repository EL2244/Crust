import Pingo.Statement.Whole
import Pingo.Statement.Ramp
import Pingo.Scores.Statement.Twist

/-! # Pingo: forgery in numbers, with no premise on the lack or the tail

The sizes of `Z` and `t` follow from the lemma on computed rotations (`Scores.Rotations`), so the figures of `Statement/Numbers` need caps
on counts alone (`Sized`). `RampSized` and `StockSized` read them for the design with its engine, the printed program for rotations
and a dealer on a ramp or of stock pieces. The engine adds `2⁻¹²²`, and the cap on calls of oracles holds `q + m`. The factor `R` stays free, and the limits in `Statement` apply. -/
noncomputable section
namespace Pingo
open Finset Real
open Common Common.Threshold Coin JointTest

/-- The caps on counts, where a pool and an answer count `h` times and a proof `p` times. -/
def Budget.Capped (N : Budget) (h p : ℕ) : Prop :=
  N.q ≤ 2 ^ 128 ∧ N.m ≤ 2 ^ 80 ∧ N.w ≤ 2 ^ 77 ∧ N.a ≤ 2 ^ 72 ∧ N.n ≤ h * 2 ^ 62 ∧ N.s ≤ p * 2 ^ 64 ∧ N.r ≤ h * 2 ^ 64
/-- The chance `x` of a forgery against the value `y` of the advantages, at the caps with `T - f` and with `T` honest signers. -/
def Budget.Figures (N : Budget) (ρ : Row) (R x y : ℝ) : Prop :=
  (N.Capped (ρ.T - ρ.f) (min ρ.active (ρ.T - ρ.f)) → x ≤ 2 ^ (-91.6 : ℝ) + 2 ^ (0.588 : ℝ) * R * max y (1 / 2 ^ 192)) ∧
  (N.Capped ρ.T ρ.active → x ≤ 2 ^ (-90.8 : ℝ) + 2 ^ (0.688 : ℝ) * R * max y (1 / 2 ^ 192))

/-- **For all strings that meet the lemma on rotations**, and each bound `y` on key-only forgery. -/
def Sized : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (deal : PMF (Dealt Γ × Pair)) (pass : Dealt Γ × Pair → Prop) (R : ℝ) (A : Adversary (scheme Γ) (Forgery (types Γ))) (N : Budget),
  Γ.Proper C h (given deal pass) → Scores.Rotations Γ.tw (1 + 2 ^ (-21.5 : ℝ)) (2 ^ (-169.9 : ℝ)) →
  (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → N.Holds A →
  ∀ y, keyOnly (deal.map fun d => (h.seen d.1, d.2)) (forger C h some A N (2 ^ 18)) ≤ y → N.Figures Γ.row R (forgery Γ C A) y

/-- **On the ten rows on a ramp**, against MLWE with a rounded secret of widths 7.2 and 1.475 and ML-DSA-65's SelfTargetMSIS. -/
def RampSized : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (shape : Shape) (C U : Finset (Fin ρ.N))
  (some : 0 < ρ.active) (R : ℝ) (N : Budget), let K := rampOf ρ
  ρ ∈ rows → ρ.key = .ramp → C ⊆ U → #U = ρ.f → ((K.deal ρ shape).toOuterMeasure {d | AllPass ρ d}).toReal * R = 1 →
  let Γ := design ρ h Scores.printed Pair ((given (K.deal ρ shape) (AllPass ρ)).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := forger C (K.handed shape U C) some (relay C A) N.relayed (2 ^ 18)
  N.relayed.Figures ρ R (κ.forgery C A - 1 / 2 ^ 122) ((1 + 2⁻¹ ^ 200) * (mlweR 7.2 1.475 (K.rounded U (7.2, 1.475) (accepting B)) +
    World.rom.stmsis65 (solving ((K.deal ρ shape).map fun d => K.seen U d.1) B)))

/-- **Under a key of stock pieces**, against the two problems of ML-DSA-65. -/
def StockSized : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (K : Pieces ρ.N) (C : Finset (Fin ρ.N)) (x : K.ι)
  (some : 0 < ρ.active) (R : ℝ) (N : Budget),
  ρ ∈ rows → #C ≤ ρ.f → (∀ u A, #A = ρ.active → (A ∩ K.holders u).Nonempty) → Disjoint (K.holders x) C →
  (K.deal.toOuterMeasure {d | AllPass ρ d}).toReal * R = 1 →
  let Γ := design ρ h Scores.printed Unit ((given K.deal (AllPass ρ)).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := forger C (ownParts Γ C ()) some (relay C A) N.relayed (2 ^ 18)
  N.relayed.Figures ρ R (κ.forgery C A - 1 / 2 ^ 122) (World.rom.mlwe65 (planting K C x (accepting B)) +
    World.rom.stmsis65 (solving (K.deal.map fun d => (ownParts Γ C ()).seen d.1) B))
end Pingo
