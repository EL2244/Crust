import MoulinTracked.Proof.Gradient.D
import MoulinTracked.Proof.Gradient.E
import MoulinTracked.Proof.Signs.PCloseC
import MoulinTracked.Proof.Signs.PDefs

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Chaos.Ph2Hol

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs Moulin.Proof.Renyi.Ad.XiG Moulin.Proof.Renyi.Ad.XiP

variable {Ξ : Type} [Fintype Ξ] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {𝔄 : Type} [Fintype 𝔄] [MeasurableSpace 𝔄]

structure CertKT (W : PSrc 𝔄 Ξ ι) (ρ gb cb ρ0 s0 σ eps vb2 : ℝ) (c : StepC)
    (P : Type) [Fintype P] (n a2 : ℕ) where
  C : CloseP P n a2 gb cb ρ0 c s0 σ eps
  G : 𝔄 → P → (ι → ℝ) → ℝ
  hGt : ∀ x π, Tame (G x π)
  hF : ∀ x y, (W.S x).F ρ y = 1 + ∑ π, G x π y
  Nx : 𝔄 → ℕ → P → ℝ
  Ncx : 𝔄 → P → ℝ
  Ntx : 𝔄 → P → ℝ
  hNx : ∀ x i π, 0 < Nx x i π
  hNcx : ∀ x π, 0 < Ncx x π
  hNtx : ∀ x π, 0 < Ntx x π
  hGN : ∀ x i π, ∫ y, G x π y ^ (2 * C.q i π) ∂(γ ι) ≤ Nx x i π ^ (2 * C.q i π)
  hGc : ∀ x π, ∫ y, G x π y ^ (2 * C.qc π) ∂(γ ι) ≤ Ncx x π ^ (2 * C.qc π)
  hGtt : ∀ x π, ∫ y, G x π y ^ (2 * C.qt π) ∂(γ ι) ≤ Ntx x π ^ (2 * C.qt π)
  d : ℕ → ℝ
  U : Matrix ι ι ℝ
  hU : Flat U
  K1 : Finset ℕ
  nk : ℕ → ℝ
  hn1 : ∀ k ∈ K1, ∫ y, FrK d U 1 k y ^ 2 ∂(γ ι) ≤ nk k ^ 2
  ch1 : ℕ → ℝ
  la1 : ℕ → ℝ
  lam21 : ℕ → ℝ
  ξ1 : ℕ → ℝ
  t1 : ℕ → ℝ
  ht1 : ∀ k ∈ K1, 1 < t1 k
  hch1 : ∀ k ∈ K1, Real.cosh √(c.β * k) ≤ ch1 k
  hla1 : ∀ k ∈ K1, 0 < la1 k
  hl11 : ∀ k ∈ K1, c.ω1 ^ 2 ≤ lam21 k
  hl21 : ∀ k ∈ K1, gb * Real.exp (c.β / (t1 k - 1)) + (1 - gb) * c.ω1 ^ 2 ≤ lam21 k
  hξ1 : ∀ k ∈ K1, 0 < ξ1 k ∧ xiSqT n (Fintype.card ι) k c.β gb c.gam c.ψ1 (ch1 k) (la1 k) (lam21 k) (nk k) (t1 k) ≤ ξ1 k ^ 2
  T2 : Finset ℕ
  deg : ℕ → ℕ
  p : 𝔄 → ℕ → MP ι
  hph : ∀ x, ∀ k ∈ T2, (p x k).IsHomogeneous (deg k)
  hpe : ∀ x, ∀ k ∈ T2, AllEv univ (p x k)
  nk2 : 𝔄 → ℕ → ℝ
  hnk0 : ∀ x, ∀ k ∈ T2, 0 < nk2 x k
  hnk : ∀ x, ∀ k ∈ T2, ∫ y, wick (p x k) y ^ 2 ∂(γ ι) ≤ nk2 x k
  ch : ℕ → ℝ
  la : ℕ → ℝ
  lam2 : ℕ → ℝ
  t2 : ℕ → ℝ
  ht2 : ∀ k ∈ T2, 1 < t2 k
  hch : ∀ k ∈ T2, Real.cosh √(c.β * deg k) ≤ ch k
  hla : ∀ k ∈ T2, 0 < la k
  hl1 : ∀ k ∈ T2, c.ω1 ^ 2 ≤ lam2 k
  hl2 : ∀ k ∈ T2, gb * Real.exp (c.β / (t2 k - 1)) + (1 - gb) * c.ω1 ^ 2 ≤ lam2 k
  nbar : ℕ → ℝ
  hnbar : ∀ k ∈ T2, 0 < nbar k
  hEnk : ∀ k ∈ T2, ∑ x, W.u x * nk2 x k ≤ nbar k
  hxs : ∑ k ∈ K1, ξ1 k + ∑ k ∈ T2, √(nbar k * xiSqGT n (deg k) c.β vb2 gb c.gam c.ψ1 (ch k) (la k) (lam2 k) (deg k) 1 (t2 k)) ≤ C.xs
  NAx : 𝔄 → ℝ
  hNAx : ∀ x, 0 < NAx x
  hNA : ∀ x, ∫ y, ((W.S x).F ρ y - 1 - ∑ k ∈ K1, FrK d U 1 k y - ∑ k ∈ T2, wick (p x k) y) ^ 2 ∂(γ ι) ≤ NAx x ^ 2
  hEN : ∀ i π, ∑ x, W.u x * Nx x i π ^ (2 * C.q i π) ≤ C.N i π ^ (2 * C.q i π)
  hENc : ∀ π, ∑ x, W.u x * Ncx x π ^ (2 * C.qc π) ≤ C.Nc π ^ (2 * C.qc π)
  hENt : ∀ π, ∑ x, W.u x * Ntx x π ^ (2 * C.qt π) ≤ C.Nt π ^ (2 * C.qt π)
  hENA : ∑ x, W.u x * NAx x ^ 2 ≤ C.NA ^ 2

end MoulinTracked.Proof.Chaos.Ph2Hol
