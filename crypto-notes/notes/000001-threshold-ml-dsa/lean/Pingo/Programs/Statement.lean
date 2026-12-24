import Pingo.Statement.Programs
import Pingo.Statement.ContentsWritten
import Pingo.Statement.Completes
import Pingo.Ramp.Statement.Written

/-! # Pingo: forgery under the integer programs, at complete contents

`FixedWhole`, `FixedRamp` and `FixedStock` of `Statement/Programs` in the notion of `Statement/Contents`, for each rule for `κ` and each test of the
dealer that asks at least the key check, on the ten rows on a ramp, the row of stock pieces and the two rows on a covering. On a ramp
the only end is MLWE with continuous errors (`A x + e` against `u + e`) at the variances of claim K7 in proofs/pingo-keys.md, which is not ML-DSA-65's instance and whose
distinguisher reads real numbers exactly. `RatedRamp` has a number for `R`, for a dealer who tests line 4 of Shape alone.

The model and the figures are those of `Statement/Programs`. Of its limits, these carry over: the work of the loop is not priced, and the
draws of the key, the masks, the locks and the bits are exact. `R` has no bound apart from `RatedRamp` and `Rate`. -/
noncomputable section
namespace Pingo.Programs
open Finset Real
open Common Common.Threshold Coin JointTest Looped Ramp

/-- **The calls of the two forgers.** -/
def Calls : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (A : Adversary (scheme Γ) (Forgery (types Γ))) (N : Budget) (L k n : ℕ), Γ.row ∈ rows → N.Holds A → ∀ o key,
  Law.Calls (fun _ => true) (fixedForger C h some A N L o key) (N.calls + (64 * (L + 1) + 2) * N.a) ∧
  Law.Calls (fun _ => true) (fixedLooped C h some A N L k n o key) (N.calls + (64 * (L + 1) + 2) * N.a)

/-- **The programs give honest secrets**, in the sense of `Statement/Completes`. -/
def HonestDraws : Prop := ∀ (Γ : Family) (D : ℤ) vec (A : Mat) (x : Part), Γ.row ∈ rows →
  Γ.draws = Scores.programs Γ.row D Γ.tw vec → Γ.tw.Fit → (∀ w, Γ.tw.turn w = (vec w).turn) → (∀ w, (vec w).Void → Γ.tw.void w) →
  x.Passes Γ.row → Honest.Draws (Γ := Γ) A x

/-- **An honest run under the programs** on ideal coins has no fault, and each signature that it gives is valid, for each dealer whose
test implies the key check and whose shares sum to the key plus the vector that the coordinator is given. No chance to sign is
bounded, and `Witness/Signs/All` shows on a ramp that it is above zero. -/
def Signs : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (X : Type) (h : ρ.T < prime) (D : ℤ)
  (deal : PMF ((X × (Fin ρ.N → Finset (Fin ρ.N) → Part)) × Pair)) pass, ρ ∈ rows → (∀ d ∈ deal.support, pass d → AllPass ρ d) →
  (∃ d ∈ deal.support, pass d) → ∀ J : Honest.Job (coded ρ h D X ((given deal pass).map Prod.swap)),
  (∀ d ∈ deal.support, ∀ A, #A = ρ.active → ∑ i ∈ A, (d.1.2 i A).share = modq d.2.1 + J.off d.1.1 A) →
  J.Deals ∧ ∀ C : Finset (Fin ρ.N), #C ≤ ρ.f → 0 < J.L.blocks.val * J.L.size → J.L.blocks.val * J.L.size ≤ 2 ^ 16 →
    J.msg.1.length < 256 → (Model.static fun _ => ρ.f : Model (scheme _)).adv (rom _) C J.broken J.network = 0

/-- **`FixedWhole` at complete contents.** -/
def Whole : Prop := ∀ (Γ : Family) (D : ℤ) vec (κ : Arith Γ) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (deal : PMF (Dealt Γ × Pair)) (pass : Dealt Γ × Pair → Prop) (R : ℝ) (A : Adversary (whole κ) (Forgery (types Γ))) (N : Budget)
  (k n : ℕ), Γ.Programmed D vec C h (given deal pass) → Scores.Rotations Γ.tw (1 + 2 ^ (-21.5 : ℝ)) (2 ^ (-169.9 : ℝ)) → κ.Fit →
  (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → N.Covers A → Ample Γ.row k n →
  ∀ y, keyOnly (deal.map fun d => (h.seen d.1, d.2)) (fixedLooped C h some (relay C A) N.relayed (2 ^ 18) k n) ≤ y →
  N.relayed.Figures Γ.row R ((Contents.wholeForgery Γ κ C A - 1 / 2 ^ 122) / 2 ^ (0.044 : ℝ)) y

/-- **On the ten rows on a ramp**, against MLWE with continuous errors and ML-DSA-65's SelfTargetMSIS. -/
def OnRamp : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (shape : Shape) (C U : Finset (Fin ρ.N)) pass
  (some : 0 < ρ.active) (R : ℝ) (N : Budget) (k n : ℕ), let K := rampOf ρ; let D : ℤ := 1024 * scale ρ
  Ample ρ k n → ρ.key = .ramp → C ⊆ U → #U = ρ.f → (∀ d ∈ (K.deal ρ shape).support, pass d → AllPass ρ d) →
  ((K.deal ρ shape).toOuterMeasure {d | pass d}).toReal * R = 1 →
  let Γ := coded ρ h D Pair ((given (K.deal ρ shape) pass).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := fixedLooped C (Handed.coded (Γ := Γ) (K.handed (h := h) shape U C)) some (relay C A) N.relayed (2 ^ 18) k n
  N.relayed.Figures ρ R ((Contents.wholeForgery Γ κ C A - 1 / 2 ^ 122) / 2 ^ (0.044 : ℝ)) ((1 + 2⁻¹ ^ 14) *
    (advantage U premise (accepting B) + World.rom.stmsis65 (solving (K.blind U) B)))

/-- **The same with Shape as rule and test, and the number of `Rate/Statement` for `R`.** -/
def RatedRamp : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (C U : Finset (Fin ρ.N))
  (some : 0 < ρ.active) (N : Budget) (k n : ℕ), let K := rampOf ρ; let D : ℤ := 1024 * scale ρ; let shape := Ramp.program ρ D
  Ample ρ k n → ρ.key = .ramp → C ⊆ U → #U = ρ.f →
  let Γ := coded ρ h D Pair ((given (K.deal ρ shape) (Spreads ρ)).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := fixedLooped C (Handed.coded (Γ := Γ) (K.handed (h := h) shape U C)) some (relay C A) N.relayed (2 ^ 18) k n
  N.relayed.Figures ρ (Rate.factor ρ) ((Contents.wholeForgery Γ κ C A - 1 / 2 ^ 122) / 2 ^ (0.044 : ℝ)) ((1 + 2⁻¹ ^ 14) *
    (advantage U premise (accepting B) + World.rom.stmsis65 (solving (K.blind U) B)))

/-- **Under a key of stock pieces**, against the two problems of ML-DSA-65. The dealer's test is the key check. -/
def OnStock : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (K : Pieces ρ.N) (C : Finset (Fin ρ.N)) (x : K.ι)
  (some : 0 < ρ.active) (R : ℝ) (N : Budget) (k n : ℕ), let D : ℤ := ((Icc 1 ρ.active).lcm id : ℕ)
  Ample ρ k n → #C ≤ ρ.f → (∀ u A, #A = ρ.active → (A ∩ K.holders u).Nonempty) → Disjoint (K.holders x) C →
  (K.deal.toOuterMeasure {d | AllPass ρ d}).toReal * R = 1 →
  let Γ := coded ρ h D Unit ((given K.deal (AllPass ρ)).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := fixedLooped C (ownParts Γ C ()) some (relay C A) N.relayed (2 ^ 18) k n
  N.relayed.Figures ρ R ((Contents.wholeForgery Γ κ C A - 1 / 2 ^ 122) / 2 ^ (0.044 : ℝ))
    (World.rom.mlwe65 (planting K C x (accepting B)) + World.rom.stmsis65 (solving (K.deal.map fun d => (ownParts Γ C ()).seen d.1) B))

/-- **The same for each test that implies the key check.** -/
def OnStockAny : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (K : Pieces ρ.N) (C : Finset (Fin ρ.N)) (x : K.ι) pass
  (some : 0 < ρ.active) (R : ℝ) (N : Budget) (k n : ℕ), let D : ℤ := ((Icc 1 ρ.active).lcm id : ℕ)
  Ample ρ k n → #C ≤ ρ.f → (∀ u A, #A = ρ.active → (A ∩ K.holders u).Nonempty) → Disjoint (K.holders x) C →
  (∀ d ∈ K.deal.support, pass d → AllPass ρ d) → (K.deal.toOuterMeasure {d | pass d}).toReal * R = 1 →
  let Γ := coded ρ h D Unit ((given K.deal pass).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := fixedLooped C (ownParts Γ C ()) some (relay C A) N.relayed (2 ^ 18) k n
  N.relayed.Figures ρ R ((Contents.wholeForgery Γ κ C A - 1 / 2 ^ 122) / 2 ^ (0.044 : ℝ))
    (World.rom.mlwe65 (planting K C x (accepting B)) + World.rom.stmsis65 (solving (K.deal.map fun d => (ownParts Γ C ()).seen d.1) B))

/-- **On the two rows on a covering**, against the two problems of ML-DSA-65. -/
def OnCover : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) turn (shape : Shape) (C : Finset (Fin ρ.N)) pass
  (some : 0 < ρ.active) (R : ℝ) (N : Budget) (k n : ℕ), let K := listedCover ρ turn shape; let D : ℤ := scale ρ
  Ample ρ k n → ρ.key = .covering → #C ≤ ρ.f → ∀ x : _ → K.ι, (∀ c, C ⊆ K.lack (x c) c) →
  (∀ d ∈ K.deal.support, pass d → AllPass ρ d) → (K.deal.toOuterMeasure {d | pass d}).toReal * R = 1 →
  let Γ := coded ρ h D Unit ((given K.deal pass).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := fixedLooped C (ownParts Γ C ()) some (relay C A) N.relayed (2 ^ 18) k n
  N.relayed.Figures ρ R ((Contents.wholeForgery Γ κ C A - 1 / 2 ^ 122) / 2 ^ (0.044 : ℝ))
    (World.rom.mlwe65 (K.planting C x (accepting B)) + World.rom.stmsis65 (solving (K.deal.map fun d => (ownParts Γ C ()).seen d.1) B))
end Pingo.Programs
