import Pingo.Ramp.Statement.Cover
import Pingo.Rate.Statement

/-! # Pingo: twelve rows with the tilted draw as a loop

The claims in numbers for the protocol with its engine, the printed program for rotations, the key check in integers, and the forger whose
tilted draw is a loop (`Statement/Written`). All other draws are exact single steps. Forgery counts at complete contents (`Statement/Contents`). On a ramp the factor `R` is the number of `Rate/Statement` if the dealer tests
what Shape tests and no more (`CheckedRated`). On a covering it has no bound. -/
noncomputable section
namespace Pingo.Ramp
open Finset
open Common Common.Threshold Coin JointTest Looped

/-- **On the ten rows on a ramp**, against MLWE with continuous errors at the variances of `proofs/pingo-keys.md` and ML-DSA-65's SelfTargetMSIS. -/
def CheckedLooped : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (C U : Finset (Fin ρ.N)) pass
  (some : 0 < ρ.active) (R : ℝ) (N : Budget) (k n : ℕ), let K := rampOf ρ; let shape := program ρ (1024 * scale ρ)
  Ample ρ k n → ρ.key = .ramp → C ⊆ U → #U = ρ.f → (∀ d, pass d → Spreads ρ d) →
  ((K.deal ρ shape).toOuterMeasure {d | pass d}).toReal * R = 1 →
  let Γ := design ρ h Scores.printed Pair ((given (K.deal ρ shape) pass).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := forgerLooped C (K.handed shape U C) some (relay C A) N.relayed (2 ^ 18) k n
  N.relayed.Figures ρ R (Contents.wholeForgery Γ κ C A - 1 / 2 ^ 122) ((1 + 2⁻¹ ^ 14) *
    (advantage U premise (accepting B) + World.rom.stmsis65 (solving (K.blind U) B)))

/-- **The same with a number for `R`**, of at most 1.131, and no premise on the rate. -/
def CheckedRated : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (C U : Finset (Fin ρ.N))
  (some : 0 < ρ.active) (N : Budget) (k n : ℕ), let K := rampOf ρ; let shape := program ρ (1024 * scale ρ)
  Ample ρ k n → ρ.key = .ramp → C ⊆ U → #U = ρ.f →
  let Γ := design ρ h Scores.printed Pair ((given (K.deal ρ shape) (Spreads ρ)).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := forgerLooped C (K.handed shape U C) some (relay C A) N.relayed (2 ^ 18) k n
  N.relayed.Figures ρ (Rate.factor ρ) (Contents.wholeForgery Γ κ C A - 1 / 2 ^ 122) ((1 + 2⁻¹ ^ 14) *
    (advantage U premise (accepting B) + World.rom.stmsis65 (solving (K.blind U) B)))

/-- **On the two rows on a covering**, with the permutations from any function `H`, against the two problems of ML-DSA-65. SHAKE256 is not
defined here, and a constant `H` can give one permutation at all places, where few deals pass. -/
def CoverLooped : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (H : Bytes → Out) (C : Finset (Fin ρ.N)) pass
  (some : 0 < ρ.active) (R : ℝ) (N : Budget) (k n : ℕ), let K := listedCover ρ (places H ρ) (program ρ (scale ρ))
  Ample ρ k n → ρ.key = .covering → #C ≤ ρ.f → ∀ x : _ → K.ι, (∀ c, C ⊆ K.lack (x c) c) → (∀ d, pass d → Spreads ρ d) →
  (K.deal.toOuterMeasure {d | pass d}).toReal * R = 1 →
  let Γ := design ρ h Scores.printed Unit ((given K.deal pass).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := forgerLooped C (ownParts Γ C ()) some (relay C A) N.relayed (2 ^ 18) k n
  N.relayed.Figures ρ R (Contents.wholeForgery Γ κ C A - 1 / 2 ^ 122) (World.rom.mlwe65 (K.planting C x (accepting B)) +
    World.rom.stmsis65 (solving (K.deal.map fun d => (ownParts Γ C ()).seen d.1) B))
end Pingo.Ramp
