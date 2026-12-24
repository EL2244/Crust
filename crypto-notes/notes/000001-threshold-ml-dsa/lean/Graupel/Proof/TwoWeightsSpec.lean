import Graupel.Proof.WeightsSpec
noncomputable section
namespace Graupel.Proof.Two.Weights
open Classical Function Common Graupel.Proof.Weights
open Graupel.Reshare.Range (chance vectors)

abbrev Drawn := Fin 40 → Fin 46080 → Fin 256
def decode (y : Drawn) : Fin 40 → Fin 46080 → ℤ := fun l k => (y l k).val - 128
def eps : ℝ := 2 ^ (-233.5 : ℝ)
def Decodes : Prop := (unif Drawn).map decode = vectors 46080 ∧
  ∀ E, chance (vectors 46080) E ≤ 2 ^ (-233.5 : ℝ) → chance (unif Drawn) (fun y => E (decode y)) ≤ .ofReal eps
def grows (d q : ℝ) : ℝ := 2 * √(eps * (d * q)) + 2 * √(2 ^ 22 * q * mass)
def floor (N : ℝ) : ℝ := √(eps * N) + 2 * √(2 ^ 22 * N * mass)
def Figures : Prop := (∀ d q N : ℝ, 0 ≤ d → 0 ≤ q → 0 ≤ N → closed 2 eps d q N (2 ^ 22) ≤ (grows d q + floor N) ^ 2) ∧
  (∀ d q : ℝ, 1 ≤ d → 0 ≤ q → 2 ^ (39.4 : ℝ) * grows d q ^ 2 ≤ d * q / 2 ^ 192) ∧
  (∀ d q : ℝ, 1 ≤ d → 0 < q → d * q / 2 ^ 192 < 2 ^ (39.6 : ℝ) * grows d q ^ 2) ∧ floor (2 ^ 84) ^ 2 ≤ 1 / 2 ^ 149
def Claims : Prop := Decodes ∧ Figures
end Graupel.Proof.Two.Weights
