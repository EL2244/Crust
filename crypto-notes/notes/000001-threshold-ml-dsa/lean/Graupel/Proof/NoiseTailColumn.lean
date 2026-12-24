import Graupel.Proof.NoiseTailTilt
open Common
noncomputable section
namespace Graupel.Proof.Noise.Tail
open Classical Finset Real Graupel.Proof.Rows
open Graupel.Proof.Games
open Graupel.RingOk (X zeta7 zeta11)

def column (σ : Emb) (v : Parts) (i : Fin 256) : ℂ := ∑ a, ∑ t, σ (row a t) * v a (cell t i)
theorem hom_columns {σ τ : Emb} (h : odd τ = odd σ) (v : Parts) : τ (RingSk.element v) = ∑ i, column σ v i * τ (RingSk.ofOk X) ^ i.val := by
  have same (a t) : τ (row a t) = σ (row a t) := by
    simp only [odd, Prod.mk.injEq] at h
    simp only [row, map_mul, map_pow, h.1, h.2.1, h.2.2]
  simp only [hom_rows, same, line, column, sum_mul, mul_sum, mul_assoc]
  exact (sum_congr rfl fun a _ => sum_comm).trans sum_comm
theorem row_energy (σ : Emb) (v : Parts) : ∑ τ : Emb with odd τ = odd σ, ‖τ (RingSk.element v)‖ ^ 2 = 256 * ∑ i, ‖column σ v i‖ ^ 2 := by
  obtain ⟨t, rfl⟩ := emb_bijective.2 σ
  rw [sum_row, ← parseval_points, sum_points]
  exact sum_congr rfl fun i _ => by rw [hom_columns (σ := emb t) (τ := emb (t.1, t.2.1, i)) (odd_emb.2 ⟨rfl, rfl⟩), embX]
theorem cycle_sum {z : ℂ} {n g : ℕ} (hz : IsPrimitiveRoot z (n + 1)) (hn : 0 < n)
    (inj : ∀ k ∈ range n, ∀ k' ∈ range n, g ^ k % (n + 1) = g ^ k' % (n + 1) → k = k')
    (onto : (range n).image (g ^ · % (n + 1)) = (range (n + 1)).erase 0) : ∑ k : Fin n, z ^ g ^ k.val = -1 := by
  have all := add_sum_erase (range (n + 1)) (z ^ ·) (mem_range.2 n.succ_pos)
  rw [hz.geom_sum_eq_zero (by omega), ← onto, sum_image inj, sum_range] at all
  simp only [← pow_mod_of_pow_eq_one hz.pow_eq_one, pow_zero] at all
  exact eq_neg_of_add_eq_zero_right all
theorem row_squares (σ : Emb) : ∑ a, ∑ t, σ (row a t) ^ 2 = -1 := by
  have five := cycle_sum (n := 4) (g := 2) ((prim_map σ (by norm_num) zeta5_prim).pow_of_coprime 2 (by norm_num))
    (by norm_num) (by decide) (by decide)
  have seven := cycle_sum (n := 6) (g := 3) ((prim_map σ (by norm_num) up7_prim).pow_of_coprime 2 (by norm_num))
    (by norm_num) (by decide) (by decide)
  have eleven := cycle_sum (n := 10) (g := 2) ((prim_map σ (by norm_num) up11_prim).pow_of_coprime 2 (by norm_num))
    (by norm_num) (by decide) (by decide)
  have all := congrArg₂ (· * ·) five (congrArg₂ (· * ·) seven eleven)
  rw [sum_mul_sum, ← Fintype.sum_prod_type', sum_mul_sum] at all
  refine Eq.trans (sum_congr rfl fun a _ => ?_) (all.trans (by norm_num))
  rw [← (finProdFinEquiv (m := 6) (n := 10)).sum_comp]
  refine sum_congr rfl fun x _ => ?_
  have := x.2.isLt
  simp only [row, map_mul, map_pow, finProdFinEquiv_apply_val]
  rw [show (x.2.val + 10 * x.1.val) / 10 = x.1 by omega, show (x.2.val + 10 * x.1.val) % 10 = x.2 by omega]
  ring
theorem column_energy (σ : Emb) {e : ℂ} (he : ‖e‖ = 1) : ∑ a, ∑ t, (e * σ (row a t)).re ^ 2 ≤ 120.5 := by
  simp only [fun a t => re_sq (show ‖e * σ (row a t)‖ = 1 by rw [norm_mul, he, norm_row, one_mul]), sum_add_distrib,
    ← sum_div, ← Complex.re_sum, mul_pow, ← mul_sum, row_squares, sum_const, card_univ, Fintype.card_fin]
  have := (Complex.re_le_norm (e ^ 2 * -1)).trans_eq (show _ = (1 : ℝ) by simp [he])
  norm_num at this ⊢; linarith
theorem columns_tilt (σ : Emb) {u : Fin 256 → ℝ} {e : Fin 256 → ℂ} (hu : ∀ i, |u i| ≤ 5) (he : ∀ i, ‖e i‖ = 1) :
    mean (partsOf sparseTernary) (fun v => .ofReal (exp (∑ i, u i * (e i * column σ v i).re))) ≤
      .ofReal (exp (∑ i, 120.5 * growth (u i ^ 2))) := by
  let b (a : Fin 4) (t : Fin 60) (i : Fin 256) : ℂ := e i * σ (row a t)
  have unit (a t i) : ‖b a t i‖ = 1 := by rw [norm_mul, he, norm_row, one_mul]
  let c (a : Fin 4) (k : Fin 15360) : ℝ := u ⟨k % 256, by omega⟩ * (b a ⟨k / 256, by omega⟩ ⟨k % 256, by omega⟩).re
  have value (a t i) : c a (cell t i) = u i * (b a t i).re := by
    have one : (⟨(cell t i).val % 256, by omega⟩ : Fin 256) = i := Fin.ext (by simp only [cell]; omega)
    have two : (⟨(cell t i).val / 256, by omega⟩ : Fin 60) = t := Fin.ext (by simp only [cell]; omega)
    simp only [c, one, two]
  have form (v : Parts) : ∑ i, u i * (e i * column σ v i).re = ∑ a, ∑ k, c a k * v a k := by
    simp only [sum_cells, value, column, mul_sum, Complex.re_sum, ← mul_assoc, Complex.mul_re _ (Int.cast _),
      Complex.intCast_re, Complex.intCast_im, mul_zero, sub_zero, b]
    exact sum_comm.trans (sum_congr rfl fun a _ => sum_comm)
  simp only [form]
  refine (parts_tilt _ fun a k => ?_).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_))
  · rw [abs_mul]
    exact (mul_le_mul (hu _) ((Complex.abs_re_le_norm _).trans_eq (unit ..)) (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
  · simp only [sum_cells, value]
    refine (sum_le_sum fun a _ => sum_le_sum fun t _ => sum_le_sum fun i _ => (congrArg growth (mul_pow ..)).trans_le
      (growth_le _ (re_sq_le (unit a t i)))).trans ?_
    rw [(sum_congr rfl fun a _ => sum_comm).trans sum_comm]
    refine sum_le_sum fun i _ => ?_
    simp only [← sum_mul]
    exact mul_le_mul_of_nonneg_right (column_energy σ (he i)) (by unfold growth; positivity)
theorem column_tilt (σ : Emb) (i : Fin 256) {u : ℝ} {e : ℂ} (hu : |u| ≤ 5) (he : ‖e‖ = 1) :
    mean (partsOf sparseTernary) (fun v => .ofReal (exp (u * (e * column σ v i).re))) ≤ .ofReal (exp (120.5 * growth (u ^ 2))) := by
  have := columns_tilt σ (u := fun k => if k = i then u else 0) (e := fun _ => e) (fun k => by split_ifs <;> simp [hu])
    fun _ => he
  simpa only [ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, ite_pow, apply_ite growth, mul_ite,
    show growth (0 ^ 2) = 0 by simp [growth], mul_zero] using this
end Graupel.Proof.Noise.Tail
