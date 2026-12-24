import Graupel.Proof.GPlanSpec
import Graupel.Proof.HeadDefs
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Head
open Finset Real Mldsa.LawG.VG
open Graupel.Proof.Plan (Windows Labels Cert)
open Graupel.Proof.Gate (bounds)

def Parts : Prop := (∀ a, noiseChance a = blur coinLaw a) ∧ (∀ a, coinLaw (a + P4) = coinLaw a) ∧ (∀ a, 0 ≤ coinLaw a) ∧
  ∑ b ∈ range P4, coinLaw b = 1 ∧ ∀ k, hat coinLaw k = coinTransform (angleOf k)
def Split : Prop := ∀ (D : ℤ → ℝ) (ι : Type) (S : Finset ι) (a : ι → ℤ) (κ : ℝ), (∀ b, D (b + P4) = D b) →
  (∀ i ∈ S, ∀ j ∈ S, a i ≡ a j [ZMOD P4] → i = j) → (∀ k, 1770 < k → k + 1770 < P4 → |smoothingTransform (angleOf k)| ≤ κ) →
  |∑ i ∈ S, blur D (a i) - ((hat D 0).re * #S + ∑ k ∈ range 1770,
    2 * (hat D (k + 1) * smoothingTransform (angleOf (k + 1)) * ∑ i ∈ S, cis (-(angleOf (k + 1) * a i))).re) / P4| ≤
    κ * √(#S) * √(∑ b ∈ range P4, D b ^ 2)
def MeanSquare : Prop := ∀ b : Fin 1770 → ℂ,
  ∑ l : Fin P4, (∑ k, (b k * cis (angleOf (k.val + 1) * l.val)).re) ^ 2 = P4 / 2 * ∑ k, ‖b k‖ ^ 2

def Cover : Prop := ∀ k, 1770 < k → k + 1770 < P4 → |smoothingTransform (angleOf k)| ≤ 1 / 2 ^ 85
def Fall : Prop := ∀ k ≤ 1770, |smoothingTransform (angleOf k)| ≤ exp (-(1977 / 10 ^ 8 * (k : ℝ) ^ 2))
def Tails : Prop := (∀ φ, |smooth φ| ≤ 14169865407) ∧
  (∀ f : ℤ → ℝ, uniformMean (fun φ => f (-smooth φ)) = uniformMean fun φ => f (smooth φ)) ∧
  ∀ x : ℝ, |x| ≤ 24 / 10 ^ 9 → uniformMean (fun φ => exp (x * smooth φ)) ≤ exp (614 * 10 ^ 14 * x ^ 2)

def Close : Prop := (∀ s : Finset ℤ, ∑ x ∈ s, |mass 223 x - mix mixOne 17365 x| ≤ 1 / 10 ^ 19) ∧
  ∀ s : Finset ℤ, ∑ x ∈ s, |mass 123 x - mix mixTwo 31483 x| ≤ 1 / 10 ^ 19
def Coin : Prop := ∀ k ≤ 1770,
  ‖coinTransform (angleOf k) - zed k * poly beta (zed k)‖ ≤ 3 / 10 ^ 19 + ‖zed k‖ * (1 / 10 ^ 18 + lattice k)
def Model : Prop := (∀ k ≤ 1770, ‖hat model k - zed k * poly beta (zed k)‖ ≤ 2 / 10 ^ 19 + ‖zed k‖ / 10 ^ 18) ∧
  ∀ a, |model a| ≤ 2 / 10 ^ 11
def LowSum : Prop := ∑ k ∈ range 1771, (if k = 0 then 1 else 2) *
  ((5 / 10 ^ 19 + ‖zed k‖ * (2 / 10 ^ 18 + lattice k)) * exp (-(1977 / 10 ^ 8 * (k : ℝ) ^ 2))) ≤ 21 / 10 ^ 16
def Near : Prop := ∀ (ι : Type) (S : Finset ι) (a : ι → ℤ), #S ≤ 2944 → (∀ i ∈ S, ∀ j ∈ S, a i ≡ a j [ZMOD P4] → i = j) →
  |∑ i ∈ S, (noiseChance (a i) - blur model (a i))| ≤ 192 / 10 ^ 25

def Curve : Prop := ∀ x ∈ Set.Icc (-0.69 : ℝ) 5.65, |plain x - 1| ≤ 33 / 10 ^ 12 ∧ |slope x| ≤ 27 / 10 ^ 12 ∧
  |rising x - plain x| ≤ 1 / 10 ^ 18 ∧
  ∀ y ∈ Set.Icc (-0.69 : ℝ) 5.65, |plain y - plain x - (y - x) * slope x| ≤ 66 / 10 ^ 13 * (y - x) ^ 2
def Steady : Prop := ∀ x ∈ Set.Icc (-0.69 : ℝ) 5.65, ∀ y ∈ Set.Icc (-0.69 : ℝ) 5.65,
  |plain y - plain x| ≤ 27 / 10 ^ 12 * |y - x|
def Smooth : Prop := ∀ a : ℤ, a ≤ 342300000000 → let e := base * lift * exp (-(a / natScale))
  (2940000000 ≤ a → |blur model a - e * plain (a / natScale)| ≤ 25 / 10 ^ 16 * e) ∧
  (2771423214 ≤ a → e * (plain (a / natScale) - 1 / 10 ^ 13) ≤ blur model a) ∧
  (-28700000000 ≤ a → blur model a ≤ e * (plain (a / natScale) + 1 / 10 ^ 13))
def Run : Prop := ∀ l < P4, ∃ (a : ℤ) (O : ℕ → ℤ), 36137856928 ≤ a ∧ a ≤ 47506772152 ∧ O 0 = 0 ∧
  (∀ j < 2688, |4096 * O j - j * P4| ≤ 16384) ∧
  ∀ f : ℤ → ℝ, ∑ i, (if signingPlan.accepts l i = true then f (signingPlan.arg l i) else 0) = ∑ j ∈ range 2688, f (a + O j)

def Mask : Prop := ∀ k, 0 < k → k ≤ 1770 →
  ‖maskTransform (angleOf k)‖ ≤ (if k = 1024 then 1024 else 1) * (1001 / 1000) / ((1 - (π * k / 4096) ^ 2 / 6) * P4)
def Band : Prop := ∀ y : ℤ,
  |P4 * (∑ l, 1 / 2 ^ 12 * noiseChance (y - signingPlan.maskOf l - signingPlan.offset)) - 1 - lowBand.eval P4 (fun _ => 1) y| ≤ 1 / 2 ^ 51

def Certified : Prop := Cert lowBand bandDamping scale
end Graupel.Proof.Head
