import Graupel.Proof.NoiseRingOrbit
noncomputable section
namespace Graupel.Proof.Noise
open Classical Finset Function Graupel.Proof.Rows
open Graupel.RingOk (X zeta7 zeta11)

theorem power_sum {z : ℂ} {n : ℕ} (hz : IsPrimitiveRoot z (n + 1)) (e : ℕ) :
    ∑ j : Fin n, (z ^ (j.val + 1)) ^ e = (if n + 1 ∣ e then (n + 1 : ℂ) else 0) - 1 := by
  have all : ∑ j ∈ range (n + 1), (z ^ e) ^ j = if n + 1 ∣ e then (n + 1 : ℂ) else 0 := by
    split_ifs with h
    · simp [(hz.pow_eq_one_iff_dvd e).2 h]
    · rw [geom_sum_eq fun k => h ((hz.pow_eq_one_iff_dvd e).1 k), ← pow_mul, mul_comm, pow_mul, hz.pow_eq_one]; simp
  rw [← all, sum_range_succ', sum_range]
  simp only [← pow_mul, mul_comm e, pow_zero, add_sub_cancel_right]
theorem trace {z : ℂ} {n g : ℕ} (hz : IsPrimitiveRoot z (n + 1)) (h0 : ∀ k : Fin n, ¬ n + 1 ∣ g ^ k.val)
    (h1 : ∀ k k' : Fin n, n + 1 ∣ n + 1 - g ^ k.val % (n + 1) + g ^ k'.val ↔ k = k') {k k' : ℕ} (hk : k < n) (hk' : k' < n) :
    ∑ j : Fin n, ((z ^ (j.val + 1)) ^ (n + 1 - g ^ k % (n + 1)) - 1) * (z ^ (j.val + 1)) ^ g ^ k' =
      if k = k' then (n + 1 : ℂ) else 0 := by
  simp only [sub_mul, one_mul, ← pow_add, sum_sub_distrib, power_sum hz, h0 ⟨k', hk'⟩, h1 ⟨k, hk⟩ ⟨k', hk'⟩, Fin.mk.injEq]
  simp
def coRow (a : Fin 4) (t : Fin 60) : RingSk := (RingSk.zeta5 ^ (5 - 2 ^ a.val % 5) - 1) *
  (RingSk.ofOk zeta7 ^ (7 - 3 ^ (t.val / 10) % 7) - 1) * (RingSk.ofOk zeta11 ^ (11 - 2 ^ (t.val % 10) % 11) - 1)
theorem dual_eq (W : Weights) : dual W = ∑ a, ∑ t, W t a • coRow a t := rfl
theorem coRow_row (i : Fin 256) (a a' : Fin 4) (t t' : Fin 60) :
    above (fun σ => σ (coRow a t) * σ (row a' t')) (point i) = if a = a' ∧ t = t' then 385 else 0 := by
  have := t.isLt; have := t'.isLt
  have five := trace (n := 4) (g := 2) (unitRoot_prim (by norm_num)) (by decide) (by decide) a.isLt a'.isLt
  have seven := trace (n := 6) (g := 3) (unitRoot_prim (by norm_num)) (by decide) (by decide)
    (show t.val / 10 < 6 by omega) (show t'.val / 10 < 6 by omega)
  have eleven := trace (n := 10) (g := 2) (unitRoot_prim (by norm_num)) (by decide) (by decide)
    (show t.val % 10 < 10 by omega) (show t'.val % 10 < 10 by omega)
  have all := congrArg₂ (· * ·) five (congrArg₂ (· * ·) seven eleven)
  rw [sum_mul_sum, ← Fintype.sum_prod_type', sum_mul_sum] at all
  rw [above_point]
  convert all using 1
  · refine sum_congr rfl fun b _ => sum_congr rfl fun r _ => ?_
    simp only [coRow, row, map_mul, map_sub, map_pow, map_one, emb5, emb7, emb11]
    ring
  · by_cases h5 : a = a'
    · by_cases h : t = t'
      · simp [h5, h]; norm_num
      · have : ¬ (t.val / 10 = t'.val / 10 ∧ t.val % 10 = t'.val % 10) := fun e => h (Fin.ext (by omega))
        by_cases h7 : t.val / 10 = t'.val / 10 <;> simp_all
    · simp [h5, Fin.val_inj]
theorem above_sum {ι : Type} [Fintype ι] (f : ι → Emb → ℂ) (z : ℂ) : above (fun σ => ∑ j, f j σ) z = ∑ j, above (f j) z :=
  sum_comm
theorem above_mul (c : ℂ) (f : Emb → ℂ) (z : ℂ) : above (fun σ => c * f σ) z = c * above f z := (mul_sum ..).symm
theorem above_congr {f g : Emb → ℂ} {z : ℂ} (h : ∀ σ : Emb, σ (RingSk.ofOk X) = z → f σ = g σ) : above f z = above g z :=
  sum_congr rfl fun σ hσ => h σ (mem_filter.1 hσ).2
theorem dual_held : Dual := fun W v z hz => by
  obtain ⟨i, -, rfl⟩ := mem_image.1 (points_eq ▸ hz)
  have split (σ : Emb) (h : σ (RingSk.ofOk X) = point i) : σ (dual W) / 385 * σ (RingSk.element v) = ∑ a, ∑ t, ∑ a', ∑ t',
      W t a * line v a' t' (point i) / 385 * (σ (coRow a t) * σ (row a' t')) := by
    simp only [dual_eq, hom_rows, h, map_sum, zsmul_eq_mul, map_mul, map_intCast, sum_div, sum_mul]
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [above_congr split]
  simp only [above_sum, above_mul, coRow_row, ite_and, mul_ite, mul_zero, sum_ite_irrel, sum_ite_eq, mem_univ, if_true,
    sum_const_zero]
  simp only [weigh, line, Int.cast_sum, Int.cast_mul, sum_mul, mul_sum, sum_div]
  rw [sum_comm (s := (univ : Finset (Fin 256)))]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm (s := (univ : Finset (Fin 256)))]
  exact sum_congr rfl fun t _ => sum_congr rfl fun j _ => by rw [cell]; ring
end Graupel.Proof.Noise
