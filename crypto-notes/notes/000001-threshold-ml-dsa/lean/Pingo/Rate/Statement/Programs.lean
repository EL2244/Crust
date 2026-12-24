import Pingo.Programs.Statement

/-! # Pingo: forgery under the integer programs, with a number for the rate

The claims join the printed programs for rotations and draws, the engine, forgery counted at complete contents, the tilted draw as a loop,
Shape as the dealer's rule and the numbers of `Rate/Statement`. On a ramp `Programs.RatedRamp` has this form against MLWE with
continuous errors, and `RangedPrograms` adds the specification's test of range. The models and limits of `Programs/Statement` and `Rate/Statement` apply. -/
noncomputable section
namespace Pingo.Rate
open Finset Real
open Common Common.Threshold Coin JointTest Looped

/-- **On the ten rows on a ramp**, against MLWE with a rounded secret and ML-DSA-65's SelfTargetMSIS. -/
def RoundedPrograms : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (C U : Finset (Fin ρ.N)) (some : 0 < ρ.active)
  (N : Budget) (k n : ℕ), let K := rampOf ρ; let shape := rampRule ρ
  Ample ρ k n → ρ.key = .ramp → C ⊆ U → #U = ρ.f →
  let Γ := coded ρ h (1024 * Ramp.scale ρ) Pair ((given (K.deal ρ shape) (AllPass ρ)).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := fixedLooped C (Handed.coded (Γ := Γ) (K.handed (h := h) shape U C)) some (relay C A) N.relayed (2 ^ 18) k n
  N.relayed.Figures ρ (factor ρ) ((Contents.wholeForgery Γ κ C A - 1 / 2 ^ 122) / 2 ^ (0.044 : ℝ)) ((1 + 2⁻¹ ^ 200) *
    (mlweR 7.2 1.475 (K.rounded U (7.2, 1.475) (accepting B)) + World.rom.stmsis65 (solving ((K.deal ρ shape).map fun d => K.seen U d.1) B)))

/-- **With the specification's test of range**, against MLWE with continuous errors at the variances of `proofs/pingo-keys.md`. -/
def RangedPrograms : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (C U : Finset (Fin ρ.N)) (some : 0 < ρ.active)
  (N : Budget) (k n : ℕ), let K := rampOf ρ; let shape := rampRule ρ
  Ample ρ k n → ρ.key = .ramp → C ⊆ U → #U = ρ.f →
  let Γ := coded ρ h (1024 * Ramp.scale ρ) Pair ((given (K.deal ρ shape) (AllRanged ρ)).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := fixedLooped C (Handed.coded (Γ := Γ) (K.handed (h := h) shape U C)) some (relay C A) N.relayed (2 ^ 18) k n
  N.relayed.Figures ρ (factor ρ) ((Contents.wholeForgery Γ κ C A - 1 / 2 ^ 122) / 2 ^ (0.044 : ℝ)) ((1 + 2⁻¹ ^ 14) *
    (Ramp.advantage U Ramp.premise (accepting B) + World.rom.stmsis65 (solving (K.blind U) B)))

/-- **On the row of stock pieces**, against the two problems of ML-DSA-65. No corrupt party holds the piece `x`. -/
def StockPrograms : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (C : Finset (Fin ρ.N)) (x : Sets ρ.N ρ.f)
  (some : 0 < ρ.active) (N : Budget) (k n : ℕ), let K := stockPieces ρ
  Ample ρ k n → ρ.key = .stock → C ⊆ x.1 →
  let Γ := coded ρ h ((Icc 1 ρ.active).lcm id : ℕ) Unit ((given K.deal (AllPass ρ)).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := fixedLooped C (ownParts Γ C ()) some (relay C A) N.relayed (2 ^ 18) k n
  N.relayed.Figures ρ 1.35 ((Contents.wholeForgery Γ κ C A - 1 / 2 ^ 122) / 2 ^ (0.044 : ℝ))
    (World.rom.mlwe65 (planting K C x (accepting B)) + World.rom.stmsis65 (solving (K.deal.map fun d => (ownParts Γ C ()).seen d.1) B))

/-- **These figures in bits.** The loss is at most 0.81 bit on a ramp and 1.065 bit for stock pieces, and 0.1 bit more at the wider caps. -/
def ProgramBits : Prop := ∀ (N : Budget) (ρ : Row) (R x y : ℝ), N.Figures ρ R ((x - 1 / 2 ^ 122) / 2 ^ (0.044 : ℝ)) y →
  ∀ b ∈ [((1.131 : ℝ), (0.81 : ℝ)), (1.35, 1.065)], R ≤ b.1 →
  (N.Capped (ρ.T - ρ.f) (min ρ.active (ρ.T - ρ.f)) → x ≤ 1 / 2 ^ 122 + 2 ^ (-91.556 : ℝ) + 2 ^ b.2 * max y (1 / 2 ^ 192)) ∧
  (N.Capped ρ.T ρ.active → x ≤ 1 / 2 ^ 122 + 2 ^ (-90.756 : ℝ) + 2 ^ (b.2 + 0.1) * max y (1 / 2 ^ 192))
end Pingo.Rate
