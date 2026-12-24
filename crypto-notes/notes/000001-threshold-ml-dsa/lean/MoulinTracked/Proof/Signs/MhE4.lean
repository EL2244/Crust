import MoulinTracked.Proof.Signs.MhE3

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology MvPolynomial
open scoped Nat NNReal ENNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ξ : Type} [Fintype Ξ]
variable {𝔄 : Type} [Fintype 𝔄] [MeasurableSpace 𝔄]

theorem hNA_avg (W : PSrc 𝔄 Ξ ι) {ρ NA B : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (T : Finset ℕ) (h0 : 0 ∉ T)
    (q : 𝔄 → ℕ → MP ι) (hq : ∀ x, ∀ K ∈ T, (q x K).IsHomogeneous K) (b : ℕ → ℝ)
    (hbT : ∀ K ∈ T, ∑ x, W.u x * ∫ u, wick (projK (W.S x) ρ K - q x K) u ^ 2 ∂(γ ι) ≤ b K)
    (hbO : ∀ K ∉ insert 0 T, ∑ x, W.u x * ∫ u, wick (projK (W.S x) ρ K) u ^ 2 ∂(γ ι) ≤ b K)
    (hB : ∀ s : Finset ℕ, (∀ K ∈ s, K ∉ insert 0 T) → ∑ K ∈ s, b K ≤ B)
    (hNA : ∑ K ∈ T, b K + B < NA ^ 2) :
    ∃ NAx : 𝔄 → ℝ, (∀ x, 0 < NAx x) ∧
      (∀ x, ∫ u, ((W.S x).F ρ u - 1 - ∑ K ∈ T, wick (q x K) u) ^ 2 ∂(γ ι) ≤ NAx x ^ 2) ∧
      ∑ x, W.u x * NAx x ^ 2 ≤ NA ^ 2 := by
  set L : 𝔄 → ℝ := fun x => ∫ u, ((W.S x).F ρ u - 1 - ∑ K ∈ T, wick (q x K) u) ^ 2 ∂(γ ι) with hL
  set g : 𝔄 → ℕ → ℝ := fun x K => ∫ u, wick (projK (W.S x) ρ K) u ^ 2 ∂(γ ι) with hg
  set r : 𝔄 → ℕ → ℝ := fun x K => ∫ u, wick (projK (W.S x) ρ K - q x K) u ^ 2 ∂(γ ι) with hr
  have hL0 : ∀ x, 0 ≤ L x := fun x => integral_nonneg fun _ => sq_nonneg _
  have hg0 : ∀ x K, 0 ≤ g x K := fun x K => integral_nonneg fun _ => sq_nonneg _
  have hsp : ∀ x, L x = ∑ K ∈ T, r x K + ∑' K : {K // K ∉ insert 0 T}, g x K := fun x =>
    hNA_split (W.S x) hρ hρ1 T h0 (q x) (hq x)
  have hsum : ∀ x, Summable fun K : {K // K ∉ insert 0 T} => W.u x * g x K := fun x =>
    (((parseval_src (W.S x) hρ hρ1).summable.comp_injective Subtype.val_injective)).mul_left _
  have t1 : ∑ x, W.u x * ∑' K : {K // K ∉ insert 0 T}, g x K ≤ B := by
    simp only [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun x _ => hsum x]
    exact tsum_out_le (fun K => ∑ x, W.u x * g x K) b (insert 0 T)
      (fun K => sum_nonneg fun x _ => mul_nonneg (W.u_nonneg x) (hg0 x K)) hbO hB
  have t2 : ∑ x, W.u x * ∑ K ∈ T, r x K ≤ ∑ K ∈ T, b K := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_le_sum hbT
  set ε := NA ^ 2 - (∑ K ∈ T, b K + B) with hε
  have hε0 : 0 < ε := by linarith
  refine ⟨fun x => √(L x + ε), fun x => Real.sqrt_pos.2 (by linarith [hL0 x]), fun x => ?_, ?_⟩
  · rw [Real.sq_sqrt (by linarith [hL0 x])]
    linarith
  · have e : ∀ x, W.u x * √(L x + ε) ^ 2 = W.u x * ∑ K ∈ T, r x K +
        W.u x * ∑' K : {K // K ∉ insert 0 T}, g x K + W.u x * ε := fun x => by
      rw [Real.sq_sqrt (by linarith [hL0 x]), hsp x]; ring
    simp only [e, sum_add_distrib, ← sum_mul, W.sum_u]
    linarith

end MoulinTracked.Proof.Signs
