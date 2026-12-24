import Ogive.Proof.Plan.Score
/-! # The steps to Lemma 3 on the integers -/
noncomputable section
namespace Ogive.Ints
open Classical Finset Function Common Real
open scoped ENNReal
open Rime.Lemmas.Sampler (Blk blk PV bound)
open Rime.Constants (Good ec void)
open RimeCapped (sure partly tries every roundTo)

/-! ## Round -/
section
variable (γ : Grid) (κ : ℝ) (A : ℕ)
/-- The point with the weight number i, and the exact weight of point k. -/
def nth (i : ℕ) : ℤ := if i < γ.h then γ.below A - i else γ.below A + 1 + i - γ.h
def weight (k : ℤ) : ℝ := γ.c / 2 ^ 64 * exp (-κ * (γ.point k - A) ^ 2)
/-- The law of Round, and its exact law. -/
def law : PMF (Option ℤ) := (fun U : Fin (2 ^ 112) => γ.round A U) <$> unif _
def exact : PMF (Option ℤ) := partly fun k => .ofReal (weight γ κ A k)
/-- The ranges of a grid with the constant κ. -/
structure Sized : Prop where
  sizes : 2 ≤ γ.h ∧ γ.h ≤ 9 ∧ 2 * γ.h ≤ γ.N ∧ 16 ≤ γ.D ∧ γ.D < 2 ^ 15 ∧ 2 ^ 63 ≤ γ.c ∧ 25 * γ.c ≤ 16 * 2 ^ 64
  scale : κ * 2 ^ 155 - 1 ≤ γ.KAP ∧ γ.KAP ≤ κ * 2 ^ 155
  widths : 1 ≤ κ * γ.D ^ 2 ∧ κ * (γ.D + 2) ^ 2 ≤ 1.28 ∧ κ * (2 * (γ.h + 1) * γ.D + 3) ≤ 1 / 2 ^ 9 ∧ 72.5 ≤ κ * (γ.h * γ.D) ^ 2
/-- At each centre the exact weights leave a mass of 2^-21. -/
def Spare : Prop := ∀ A, ∑' k, ENNReal.ofReal (weight γ κ A k) ≤ .ofReal (1 - 1 / 2 ^ 21)
end
/-- The chance v / 2^112 lies near the exact chance r. -/
def Inside (v : ℕ) (r : ℝ) : Prop := r * (1 - 1 / 2 ^ 70) - 1 / 2 ^ 111 ≤ v / 2 ^ 112 ∧ v / 2 ^ 112 ≤ r * (1 + 1 / 2 ^ 70)
def Weights : Prop := ∀ γ κ, Sized γ κ → ∀ A < γ.N * γ.D + 1,
  (γ.weights A).length = 2 * γ.h ∧ ∀ i < 2 * γ.h, Inside (γ.weights A)[i]! (weight γ κ A (nth γ A i))
def RoundNear : Prop := ∀ γ κ, Sized γ κ → Spare γ κ → ∀ A < γ.N * γ.D + 1, Close (1 / 2 ^ 103) (law γ A) (exact γ κ A)
/-- The rows meet the premise of Lemma 5. -/
def AllGridded : Prop := ∀ ρ ∈ rows, ρ.Gridded
def Heights : Prop := ∀ ρ ∈ rows, ρ.L ≠ 0 → ρ.Height
/-- At each centre some coin gives a point. -/
def Hits : Prop := ∀ ρ ∈ rows, ρ.L ≠ 0 → ∀ u, ∃ coin, (ρ.roundAt u coin).isSome

/-! ## Nonces -/
def firstLaw (T : Blk) : PMF (Option (Vec 5 ℤ)) := Lanes.draw T 5 <$> unif _
def FirstLe : Prop := ∀ T, firstLaw T none ≤ .ofReal void ∧ ∀ z, firstLaw T (some z) ≤ .ofReal (∏ i, PV T (z i))
/-- Each value of a lane lies within the bound of its variance. -/
def LaneSize : Prop := ∀ num den, 0 < den → den ≤ 4 * num → num ≤ 496 * 4 ^ 12 * den → ∀ n X p, |Lanes.value n (blk num den) X p| ≤ bound num den
/-- An exact draw whose first part does not fail. -/
def exactDraw (ρ : Row) (A : Mat) : PMF (Option Pair) := do
  let z ← each _ fun _ => gauss √(32 * ρ.V)
  let x ← each _ fun p => roundTo ρ.step ρ.V ρ.norm (A.app (modq z) p) 0
  pure ((every x).map (z, ·))
/-- On a good matrix it is kept with the chance γ₀, up to e_s, and a kept draw is an exact nonce. -/
def Kept : Prop := ∀ (ρ : Row) A, 1183 ^ 2 < ρ.V → ρ.L ≠ 0 → ρ.Gridded → Good A →
  .ofReal ((16 * ρ.L / (q * ρ.norm)) ^ 1536 / ec) ≤ (Option.isSome <$> exactDraw ρ A) true ∧ sure (exactDraw ρ A) = ρ.exactNonce A
/-- Lower bounds on γ₀ / e_s. -/
def Often : Prop := ∀ ρ ∈ rows, ρ.L ≠ 0 →
  (if ρ.L = 22 then 0.25 else if ρ.L = 24 then 0.55 else if ρ.V = 133300000 then 0.8 else 0.7) ≤ (16 * ρ.L / (q * ρ.norm)) ^ 1536 / ec
/-- The condition of no failure. -/
def Conditioned : Prop := ∀ (β : Type) [Inhabited β] (p p' : PMF (Option β)) (x γ : ℝ), 0 ≤ x → x ≤ 1 / 2 ^ 60 → 0.05 ≤ γ →
  renyi (2 ^ 14) p p' ≤ .ofReal (1 + x) → .ofReal γ ≤ (Option.isSome <$> p') true →
  renyi (2 ^ 14) (sure p) (sure p') ≤ .ofReal (1 + 1.001 * x / γ) ∧ (Option.isSome <$> p) true ≠ 0

/-! ## The joins -/
def ToRound : Prop := Weights → RoundNear
def ToGrids : Prop := Weights → Heights → Grids ∧ Hits
def ToDrawn : Prop := Grids → Hits → Often → Drawn ∧ NonceSize
end Ogive.Ints
