import Moulin.Proof.Chain.DitherTry
noncomputable section
namespace Moulin.Proof.Chain.Dither
open Classical Function Shared.Games Common Moulin.Proof.Box MeasureTheory
open scoped ENNReal
open Shared.Gauss.Numbers (RealPair gaussAt onCoset dens)
open Moulin.Proof.Renyi (γ γ1)
abbrev Sm (cls : Class) (A : Mat) : Prop := Smoothing.Good ((floors cls).1 ^ 2) ((floors cls).2 ^ 2) A
section
variable {cls : Class} {A : Mat} {i : Fin 4} {μ : RealPair} {w : Vec 6 Fq} {y : Pair} (G : Sm cls A)
include G
theorem total_rest' (μ w) : let S := total (rest cls.row.d1 cls.row.lift1) (rest cls.row.d2 cls.row.lift2) A μ w
    .ofReal (1 - 1 / 2 ^ 240) ≤ count * S ∧ count * S ≤ .ofReal (1 + 1 / 2 ^ 240) ∧ ∀ n, count * S * (n * S⁻¹) = count * n := by
  intro S
  obtain ⟨a, b⟩ := fits cls
  obtain ⟨l, u⟩ := total_near G a.floor_pos b.floor_pos a.le_rest b.le_rest μ w
  have h0 : S ≠ 0 := fun e => by
    rw [show total .. = 0 from e, mul_zero] at l
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 small.2)).not_ge l
  have h1 : S ≠ ⊤ := fun e => by
    rw [show total .. = ⊤ from e, ENNReal.mul_top count_ne_zero] at u
    exact ENNReal.ofReal_ne_top (top_le_iff.1 u)
  exact ⟨l, u, fun n => by rw [mul_comm n, mul_assoc, ← mul_assoc S, ENNReal.mul_inv_cancel h0 h1, one_mul]⟩
theorem le_blur' : count * normal (width cls.row.d1) (width cls.row.d2) μ y ≤
    .ofReal (1 + 1 / 2 ^ 240) * blur cls.row A i μ (image A y) y := by
  rw [← normal_mix (i := i), blur_apply, ← lintegral_const_mul' _ _ count_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  obtain ⟨-, u, e⟩ := total_rest' G (noisy cls.row i μ z) (image A y)
  rw [onCoset_apply (fits cls).1.rest_pos (fits cls).2.rest_pos, if_pos rfl, ← e]
  exact mul_le_mul_left u _
theorem blur_le' : .ofReal (1 - 1 / 2 ^ 240) * blur cls.row A i μ w y ≤
    count * normal (width cls.row.d1) (width cls.row.d2) μ y := by
  rw [← normal_mix (i := i), blur_apply, ← lintegral_const_mul' _ _ count_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  obtain ⟨l, -, e⟩ := total_rest' G (noisy cls.row i μ z) w
  rw [onCoset_apply (fits cls).1.rest_pos (fits cls).2.rest_pos, ← e]
  refine mul_le_mul' l (mul_le_mul_left ?_ _)
  split_ifs
  exacts [le_rfl, zero_le]
theorem blur_le_gaussAt' : count⁻¹ * blur cls.row A i μ w y ≤
    .ofReal swapped * gaussAt (width cls.row.d1) (width cls.row.d2) μ y := by
  obtain ⟨a, b⟩ := fits cls
  have p := sub_pos.2 small.2
  have h := (blur_le' (i := i) (μ := μ) (w := w) (y := y) G).trans
    (mul_le_mul_right (normal_le_gaussAt G a.floor_pos b.floor_pos a.le_width b.le_width μ y) _)
  rw [swapped, ENNReal.ofReal_div_of_pos p, ENNReal.div_eq_inv_mul, mul_assoc,
    ENNReal.inv_mul_le_iff count_ne_zero count_ne_top, mul_left_comm,
    ← ENNReal.mul_le_iff_le_inv (ENNReal.ofReal_pos.2 p).ne' ENNReal.ofReal_ne_top]
  exact h
end
variable {cls : Class} {A : Mat} (x : Pair) (a : Both Fp)
theorem try_le' (G : Sm cls A) (i : Fin 4) (F : Pair → Pair → ℝ≥0∞) :
    mean (dither cls.row) (fun d => F (residue cls.row (modP x - a) d) (d + residue cls.row (modP x - a) d)) ≤
    .ofReal dithered * mean (unif (Both Fp)) fun e => mean (unif (Vec 6 Fq)) fun w =>
      mean (blur cls.row A i (centre cls.row (blank x a e)) w) fun y => F (blank x a e).e (back cls.row (blank x a e) y) := by
  let H (p : Both Fp × Pair) : ℝ≥0∞ := unif (Both Fp) p.1 * (unif (Vec 6 Fq) (image A p.2) *
    (blur cls.row A i (centre cls.row (blank x a p.1)) (image A p.2) p.2 * F (blank x a p.1).e (back cls.row (blank x a p.1) p.2)))
  calc _ ≤ ∑' d, .ofReal dithered * H (residues cls.row x a d, rounded cls.row x a d) := ENNReal.tsum_le_tsum fun d => by
        simp only [H, back_rounded, blank_e, ← mul_assoc]
        refine mul_le_mul_left ((dither_le x a d).trans ?_) _
        rw [show dithered = chain ^ 2816 * (1 + 1 / 2 ^ 240) from rfl, ENNReal.ofReal_mul (pow_pos chain_pos _).le, mul_assoc,
          mul_assoc, mul_assoc, unif_w]
        refine mul_le_mul_right ?_ _
        rw [mul_left_comm]
        refine mul_le_mul_right ?_ _
        rw [mul_left_comm, ← ENNReal.mul_le_iff_le_inv count_ne_zero count_ne_top]
        exact le_blur' G
    _ ≤ .ofReal dithered * ∑' p, H p := by
        rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective (pair_injective _ x a) H) _
    _ ≤ _ := by
        refine mul_le_mul_right ?_ _
        rw [ENNReal.tsum_prod']
        refine ENNReal.tsum_le_tsum fun e => ?_
        simp only [H]
        rw [ENNReal.tsum_mul_left]
        refine mul_le_mul_right ?_ _
        unfold mean
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        exact ENNReal.tsum_le_tsum fun y => ENNReal.le_tsum (f := fun w => unif (Vec 6 Fq) w *
          (blur cls.row A i (centre cls.row (blank x a e)) w y * F (blank x a e).e (back cls.row (blank x a e) y))) (image A y)
end Moulin.Proof.Chain.Dither
