import Graupel.Proof.Rejection.HermL5Mem
import Graupel.Proof.Rejection.HermShellTail
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped NNReal ENNReal

namespace Mldsa.LawG
open Mldsa.LawG.HermSpec

theorem herm_l5_lp {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (d : ℕ → ℝ) (U : Matrix ι ι ℝ)
    (hU : Flat U) (Ks : Finset ℕ) (p P : ℝ) (hp : 0 < p) (hP : p < P) (n : ℕ) (R : ℕ → ℕ → ℝ)
    (x θ L t4 τ e : ℕ → ℝ) (hR : ∀ i ≤ n, ∀ k ∈ Ks, 0 < R i k) (hx : ∀ i ≤ n, 0 ≤ x i)
    (hθ : ∀ i ≤ n, 0 ≤ θ i) (hL : ∀ i ≤ n, 0 ≤ L i) (hτ0 : ∀ i, 0 ≤ τ i)
    (hτ : ∀ i ≤ n, ∑ k ∈ Ks, l5 (Fintype.card ι) (d k) k (R i k)
      (2 * √(x i / Fintype.card ι) + 2 * x i / Fintype.card ι) (t4 i) ≤ τ i)
    (he : ∀ i ≤ n, 2 * Real.exp (-x i) + 2 * Fintype.card ι * Real.exp (-L i ^ 2 / 2)
      + Real.exp (-(θ i * Fintype.card ι * t4 i)) * E4 (θ i) (L i) ^ Fintype.card ι ≤ e i) :
    ∫ y, |∑ k ∈ Ks, FrK d U 1 k y| ^ p ∂gaussian ι ≤ τ 0 ^ p + ∑ i ∈ range n, e i * τ (i + 1) ^ p
      + (∫ y, |∑ k ∈ Ks, FrK d U 1 k y| ^ P ∂gaussian ι) ^ (p / P) * e n ^ (1 - p / P) := by
  have hP0 : 0 < P := hp.trans hP
  have hc : Continuous fun y => ∑ k ∈ Ks, FrK d U 1 k y :=
    continuous_finsetSum _ fun k _ => (herm_frkmem ι d U k 1).1
  have hm : MemLp (fun y => ∑ k ∈ Ks, FrK d U 1 k y) (P.toNNReal : ℝ≥0∞) (gaussian ι) :=
    memLp_finsetSum _ fun k _ => (herm_frkmem ι d U k P.toNNReal).2
  have hi : Integrable (fun y => |∑ k ∈ Ks, FrK d U 1 k y| ^ P) (gaussian ι) := by
    have h0 : (P.toNNReal : ℝ≥0∞) ≠ 0 := by simpa using hP0
    have := hm.integrable_norm_rpow h0 ENNReal.coe_ne_top
    simpa [Real.coe_toNNReal P hP0.le] using this
  exact (herm_shells _ (gaussian ι) _ p P n τ e hc.measurable hp hP hi hτ0 fun i hi' =>
    (herm_l5tail ι d U hU Ks (R i) (x i) (θ i) (L i) (t4 i) (τ i) (hR i hi') (hx i hi') (hθ i hi')
      (hL i hi') (hτ i hi')).trans (he i hi')).2

end Mldsa.LawG
