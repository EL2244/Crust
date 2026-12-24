import Graupel.Proof.Rejection.HermAlg
import Graupel.Proof.Rejection.LpBase
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Nat

namespace Mldsa.LawG

lemma h_zero (x : ℝ) : h' 0 x = 1 := by simp [h', herm_rec.1]

lemma integral_h {k : ℕ} (hk : k ≠ 0) : ∫ x, h' k x ∂gaussian₁ = 0 := by
  have := herm_ortho k 0
  simpa [h_zero, hk] using this

lemma pairJ_sum {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] (q : ℕ)
    {X : α → ℝ} (hX : AllMom μ X) (s : Finset ℕ) (a : ℕ → ℝ) {l : ℕ → α → ℝ}
    (hl : ∀ m, AllMom μ (l m)) :
    pairJ μ q X (fun x => ∑ m ∈ s, a m * l m x) = ∑ m ∈ s, a m * pairJ μ q X (l m) := by
  unfold pairJ
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ fun m _ => ((hX.pow _).mul ((hl m).const_mul _)).integrable, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← mul_div_assoc, ← integral_const_mul]
  congr 2
  funext x; ring

lemma pairJ_scale {α : Type} [MeasurableSpace α] {μ : Measure α} {q : ℕ} (hq : 1 ≤ q)
    {X : α → ℝ} (hX : AllMom μ X) {c : ℝ} (hc : c ≠ 0) (Y : α → ℝ) :
    pairJ μ q (fun x => c * X x) Y = c * pairJ μ q X Y := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hp : (0 : ℝ) < 2 * ((r + 1 : ℕ) : ℝ) := by positivity
  unfold pairJ
  rw [nrm_const_mul hp c hX.aesm]
  have e1 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
  have e2 : 2 * (r + 1) - 2 = 2 * r := by omega
  rw [e1, e2, mul_pow, (even_two_mul r).pow_abs]
  have : ∫ x, (c * X x) ^ (2 * r + 1) * Y x ∂μ
      = c ^ (2 * r) * (c * ∫ x, X x ^ (2 * r + 1) * Y x ∂μ) := by
    rw [← integral_const_mul, ← integral_const_mul]
    congr 1; funext x; ring
  rw [this, mul_div_mul_left _ _ (pow_ne_zero _ hc), mul_div_assoc]

lemma l3_head {q M : ℕ} {ν w θ κ : ℕ → ℝ} (H : L3Hyp q M ν w θ κ) (a0 a1 : ℝ) :
    nrm gaussian₁ (2 * q) (fun y => a0 + a1 * h' 2 y) ^ 2
      + ∑ m ∈ Icc 2 M, pairJ gaussian₁ q (fun y => a0 + a1 * h' 2 y) (h' (2 * m)) ^ 2 / (θ m * ν m ^ 2)
      ≤ a0 ^ 2 + κ 1 ^ 2 * a1 ^ 2 := by
  have hq := H.q_pos
  have hp : (0 : ℝ) < 2 * (q : ℝ) := by positivity
  by_cases h1 : a1 = 0
  · subst h1
    simp only [zero_mul, add_zero]
    rw [nrm_const hp, sq_abs, Finset.sum_eq_zero]
    · simp
    · intro m hm
      have : 2 * m ≠ 0 := by have := (Finset.mem_Icc.1 hm).1; omega
      simp [pairJ, integral_const_mul, integral_h this]
  · have hX : AllMom gaussian₁ fun y => a0 / a1 + h' 2 y := (AllMom.const _).add (allMom_h 2)
    have e : (fun y => a0 + a1 * h' 2 y) = fun y => a1 * (a0 / a1 + h' 2 y) := by
      funext y; field_simp
    rw [e, nrm_const_mul hp a1 hX.aesm]
    simp_rw [pairJ_scale hq hX h1]
    have k := mul_le_mul_of_nonneg_right (H.κ_one (a0 / a1)) (sq_nonneg a1)
    have e2 : ∑ m ∈ Icc 2 M, (a1 * pairJ gaussian₁ q (fun y => a0 / a1 + h' 2 y) (h' (2 * m))) ^ 2
        / (θ m * ν m ^ 2) = (∑ m ∈ Icc 2 M, jA q (a0 / a1) m ^ 2 / (θ m * ν m ^ 2)) * a1 ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      unfold jA; ring
    have e3 : (a0 / a1) ^ 2 * a1 ^ 2 = a0 ^ 2 := by field_simp
    rw [e2, mul_pow, sq_abs]
    nlinarith

lemma l3_tail {q M : ℕ} {ν w θ κ : ℕ → ℝ} (H : L3Hyp q M ν w θ κ) (a : ℕ → ℝ) :
    nrm gaussian₁ (2 * q) (fun y => ∑ m ∈ Icc 2 M, a m * h' (2 * m) y) ^ 2
      ≤ ∑ m ∈ Icc 2 M, a m ^ 2 * ν m ^ 2 / w m := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast H.q_pos
  have hp : (0 : ℝ) < 2 * (q : ℝ) := by positivity
  have h1 : nrm gaussian₁ (2 * q) (fun y => ∑ m ∈ Icc 2 M, a m * h' (2 * m) y)
      ≤ ∑ m ∈ Icc 2 M, |a m| * ν m := by
    refine (nrm_sum_le (by linarith) _ fun m _ => ((allMom_h _).const_mul _).memLp _).trans ?_
    refine Finset.sum_le_sum fun m hm => ?_
    rw [nrm_const_mul hp _ (allMom_h _).aesm]
    exact mul_le_mul_of_nonneg_left (H.ν_ge m hm) (abs_nonneg _)
  have h2 : (∑ m ∈ Icc 2 M, |a m| * ν m) ^ 2
      ≤ (∑ m ∈ Icc 2 M, w m) * ∑ m ∈ Icc 2 M, a m ^ 2 * ν m ^ 2 / w m := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun m hm => (H.w_pos m hm).le)
      (fun m hm => by have := H.w_pos m hm; positivity) fun m hm => ?_
    have := H.w_pos m hm
    rw [mul_pow, sq_abs]
    apply le_of_eq; field_simp
  have h3 : 0 ≤ ∑ m ∈ Icc 2 M, a m ^ 2 * ν m ^ 2 / w m :=
    Finset.sum_nonneg fun m hm => by have := H.w_pos m hm; positivity
  calc _ ≤ _ := pow_le_pow_left₀ (nrm_nonneg _ _) h1 2
    _ ≤ _ := h2
    _ ≤ _ := by nlinarith [H.w_sum]

lemma sum_range_split {M : ℕ} (hM : 1 ≤ M) (f : ℕ → ℝ) :
    ∑ m ∈ range (M + 1), f m = f 0 + f 1 + ∑ m ∈ Icc 2 M, f m := by
  induction M, hM using Nat.le_induction with
  | base => simp [Finset.sum_range_succ]
  | succ n hn ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]; ring

theorem l3_of (hS : SmoothSpec) : L3Spec := by
  intro q M ν w θ κ H a
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast H.q_pos
  have hX : AllMom gaussian₁ fun y => a 0 + a 1 * h' 2 y := (AllMom.const _).add ((allMom_h 2).const_mul _)
  have hY : AllMom gaussian₁ fun y => ∑ m ∈ Icc 2 M, a m * h' (2 * m) y :=
    AllMom.sum _ fun m _ => (allMom_h _).const_mul _
  have e : (fun y => ∑ m ∈ range (M + 1), a m * h' (2 * m) y)
      = fun y => (a 0 + a 1 * h' 2 y) + ∑ m ∈ Icc 2 M, a m * h' (2 * m) y := by
    funext y; rw [sum_range_split H.M_pos]; simp [h_zero]
  have s := hS ℝ gaussian₁ q H.q_pos _ _ hX hY
  rw [pairJ_sum q hX _ a (l := fun m => h' (2 * m)) fun m => allMom_h _] at s
  have hh := l3_head H (a 0) (a 1)
  have ht := mul_le_mul_of_nonneg_left (l3_tail H a) (show (0 : ℝ) ≤ 2 * q - 1 by linarith)
  rw [e, sum_range_split H.M_pos, H.κ_zero]
  have hc : 2 * ∑ m ∈ Icc 2 M, a m * pairJ gaussian₁ q (fun y => a 0 + a 1 * h' 2 y) (h' (2 * m))
      + (2 * q - 1) * ∑ m ∈ Icc 2 M, a m ^ 2 * ν m ^ 2 / w m
      ≤ ∑ m ∈ Icc 2 M, pairJ gaussian₁ q (fun y => a 0 + a 1 * h' 2 y) (h' (2 * m)) ^ 2 / (θ m * ν m ^ 2)
        + ∑ m ∈ Icc 2 M, κ m ^ 2 * a m ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m hm => ?_
    set j := pairJ gaussian₁ q (fun y => a 0 + a 1 * h' 2 y) (h' (2 * m))
    have hT : 0 < θ m * ν m ^ 2 := mul_pos (H.θ_pos m hm) (pow_pos (H.ν_pos m hm) 2)
    have y1 : 2 * (a m * j) ≤ j ^ 2 / (θ m * ν m ^ 2) + θ m * ν m ^ 2 * a m ^ 2 := by
      rw [← sub_nonneg]
      have : j ^ 2 / (θ m * ν m ^ 2) + θ m * ν m ^ 2 * a m ^ 2 - 2 * (a m * j)
          = (j - θ m * ν m ^ 2 * a m) ^ 2 / (θ m * ν m ^ 2) := by
        set T := θ m * ν m ^ 2
        field_simp; ring
      rw [this]; positivity
    have y2 := mul_le_mul_of_nonneg_right (H.κ_ge m hm) (sq_nonneg (a m))
    have y3 : ((2 * q - 1) / w m + θ m) * ν m ^ 2 * a m ^ 2
        = (2 * q - 1) * (a m ^ 2 * ν m ^ 2 / w m) + θ m * ν m ^ 2 * a m ^ 2 := by ring
    linarith
  linarith

theorem evenTensor_of (hS : SmoothSpec) (hT : TensorSpec) : EvenTensorSpec := by
  intro q M ν w θ κ H ι _ _ T hTm a
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast H.q_pos
  exact hT ι (2 * q) (by linarith) M (fun _ m => h' (2 * m)) (fun _ => κ) (fun _ _ => allMom_h _)
    (fun _ _ => measurable_h _) (fun _ => l3_of hS q M ν w θ κ H) T hTm a

end Mldsa.LawG
