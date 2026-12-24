import Rime.Proof.Lemmas.CommitReveal.GESib
import Rime.Proof.Lemmas.Gadget.Fresh

open Finset Matrix
open scoped BigOperators

namespace Rime.Lemmas.Hybrids.C
open Common.Smoothing (nega rmul)
open Rime.Lemmas.SampleInBall (ball weight mem_ball card_ball ball_nonempty sum_ball_prod support_mem_powersetCard)

def cR (c : Fin 256 → ℤ) : Fin 256 → ℝ := fun k => (c k : ℝ)
def Q (a x : Fin 256 → ℝ) : ℝ := x ⬝ᵥ (nega a *ᵥ x)
def SA (a : Fin 256 → ℝ) : Prop := (nega a).IsSymm
def conj (a : Fin 256 → ℝ) : Fin 256 → ℝ := fun m => if m = 0 then a 0 else -a (-m)
def energy (c : Fin 256 → ℤ) : ℝ := ∑ m ∈ univ.erase 0, (rmul (cR c) (conj (cR c)) m) ^ 2
noncomputable def psi (u : ℝ) : ℝ := if u = 0 then 1 else 2 * (Real.cosh u - 1) / u ^ 2
noncomputable def avgB (w : ℕ) (F : (Fin 256 → ℤ) → ℝ) : ℝ := (∑ c ∈ ball w, F c) / (ball w).card

def Thm1 : Prop := ∀ (a : ℕ → Fin 256 → ℝ) (U θ β : ℕ → ℝ), (∀ k, SA (a k)) → (∀ k, a k 0 = 0) →
  (∀ k ∈ Icc 2 49, ∀ c ∈ ball (k - 1), ∀ j, c j = 0 → |2 * (nega (a k) *ᵥ cR c) j| ≤ U k) →
  (∀ k ∈ Icc 2 49, 0 ≤ U k ∧ psi (U k) ≤ θ k) →
  (∀ k ∈ Icc 2 49, ∀ c ∈ ball (k - 1),
    Q (a k) (cR c) + 2 * θ k / (257 - k : ℕ) * ((nega (a k) *ᵥ cR c) ⬝ᵥ (nega (a k) *ᵥ cR c))
      ≤ Q (a (k - 1)) (cR c) + β k) →
  avgB 49 (fun c => Real.exp (Q (a 49) (cR c))) ≤ Real.exp (∑ k ∈ Icc 2 49, β k)

def Udet : Prop := ∀ (a : Fin 256 → ℝ) (k : ℕ) (c : Fin 256 → ℤ) (j : Fin 256) (u : ℝ), a 0 = 0 →
  c ∈ ball (k - 1) → c j = 0 → 0 ≤ u →
  |2 * (nega a *ᵥ cR c) j| ≤ (k - 1 : ℕ) * u + ∑ m ∈ univ.erase 0, max 0 (2 * |a m| - u)

end Rime.Lemmas.Hybrids.C
