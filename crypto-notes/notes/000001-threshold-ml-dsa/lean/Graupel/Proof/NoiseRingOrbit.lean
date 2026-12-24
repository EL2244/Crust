import Graupel.Proof.BindFrame
import Graupel.Proof.NoiseRingAutos
noncomputable section
namespace Graupel.Proof.Noise
open Classical Finset Function Graupel.Proof.Rows
open Graupel.RingOk (X zeta7 zeta11)

def cell (t : Fin 60) (i : Fin 256) : Fin 15360 := ⟨256 * t + i, by omega⟩
theorem sum_cells {M : Type} [AddCommMonoid M] (f : Fin 15360 → M) : ∑ k, f k = ∑ t, ∑ i, f (cell t i) := by
  rw [← (finProdFinEquiv (m := 60) (n := 256)).sum_comp f, Fintype.sum_prod_type]
  exact sum_congr rfl fun t _ => sum_congr rfl fun i _ => congrArg f (Fin.ext (add_comm _ _))
def row (a : Fin 4) (t : Fin 60) : RingSk := RingSk.zeta5 ^ 2 ^ a.val * RingSk.ofOk zeta7 ^ 3 ^ (t.val / 10) * RingSk.ofOk zeta11 ^ 2 ^ (t.val % 10)
def line (v : Parts) (a : Fin 4) (t : Fin 60) (z : ℂ) : ℂ := ∑ i, (v a (cell t i) : ℂ) * z ^ i.val
theorem hom_rows (σ : Emb) (v : Parts) : σ (RingSk.element v) = ∑ a, ∑ t, σ (row a t) * line v a t (σ (RingSk.ofOk X)) := by
  rw [RingSk.element, map_value, partsValue]
  refine sum_congr rfl fun a _ => (sum_cells _).trans (sum_congr rfl fun t _ => ?_)
  rw [line, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have := t.isLt; have := i.isLt
  simp only [cell, row, map_mul, map_pow, zsmul_eq_mul]
  rw [show (256 * t.val + i.val) % 256 = i by omega, show (256 * t.val + i.val) / 2560 = t / 10 by omega,
    show (256 * t.val + i.val) / 256 = t by omega]
  ring
theorem norm_root (σ : Emb) {y : RingSk} {n : ℕ} (hn : n ≠ 0) (h : IsPrimitiveRoot y n) : ‖σ y‖ = 1 :=
  (prim_map σ hn h).norm'_eq_one hn
theorem norm_row (σ : Emb) (a : Fin 4) (t : Fin 60) : ‖σ (row a t)‖ = 1 := by
  simp only [row, map_mul, map_pow, norm_mul, norm_pow, norm_root σ (by norm_num) zeta5_prim,
    norm_root σ (by norm_num) up7_prim, norm_root σ (by norm_num) up11_prim, one_pow, mul_one]
theorem size_cells (v : Parts) : size v ^ 2 = ∑ a, ∑ t, ∑ i, (v a (cell t i) : ℝ) ^ 2 :=
  (Real.sq_sqrt (by positivity)).trans (sum_congr rfl fun _ _ => sum_cells _)
theorem size_nonneg (v : Parts) : 0 ≤ size v := Real.sqrt_nonneg _
theorem parseval_points (c : Fin 256 → ℂ) : ∑ z ∈ points, ‖∑ i, c i * z ^ i.val‖ ^ 2 = 256 * ∑ i, ‖c i‖ ^ 2 := by
  have := Bind.frame_X (unitRoot_prim (m := 512) (by norm_num)) c
  rw [sum_points]
  simp only [point, mul_comm (c _)]
  exact le_antisymm this.2 this.1
theorem one_embedding (σ : Emb) (v : Parts) : ‖σ (RingSk.element v)‖ ^ 2 ≤ 240 * ∑ a, ∑ t, ‖line v a t (σ (RingSk.ofOk X))‖ ^ 2 := by
  rw [hom_rows, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (sq_sum_le_card_mul_sum_sq.trans ?_)
  simp [norm_row]
theorem apart {J : Type} [Fintype J] (τ : J → Emb) (h : Injective fun j => τ j (RingSk.ofOk X)) (v : Parts) :
    ∑ j, ‖τ j (RingSk.element v)‖ ^ 2 ≤ 61440 * size v ^ 2 := by
  have each (a t) : ∑ j, ‖line v a t (τ j (RingSk.ofOk X))‖ ^ 2 ≤ 256 * ∑ i, (v a (cell t i) : ℝ) ^ 2 := by
    rw [← sum_image (f := fun z => ‖line v a t z‖ ^ 2) fun _ _ _ _ e => h e]
    refine (sum_le_sum_of_subset_of_nonneg (t := points) (fun z hz => ?_) fun _ _ _ => sq_nonneg _).trans ?_
    · obtain ⟨j, -, rfl⟩ := mem_image.1 hz
      exact mem_image_of_mem _ (mem_univ _)
    · simp only [line, parseval_points, Complex.norm_intCast, sq_abs, le_refl]
  refine (sum_le_sum fun j _ => one_embedding (τ j) v).trans ?_
  rw [← mul_sum, sum_comm, size_cells, show (61440 : ℝ) = 240 * 256 by norm_num, mul_assoc, mul_sum _ _ 256]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) (by norm_num)
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun t _ => each a t
theorem paired {J : Type} [Fintype J] (τ : J → Emb) (h : Injective fun j => τ j (RingSk.ofOk X))
    (h' : ∀ j k, τ j (RingSk.ofOk X) * τ k (RingSk.ofOk X) ≠ 1) (v : Parts) : ∑ j, ‖τ j (RingSk.element v)‖ ^ 2 ≤ 30720 * size v ^ 2 := by
  have cross (j k) : τ j (RingSk.ofOk X) ≠ (starRingEnd ℂ) (τ k (RingSk.ofOk X)) := fun e => h' j k (by
    rw [e, Complex.conj_mul', norm_root _ (by norm_num) upX_prim]; simp)
  have := apart (Sum.elim τ fun j => (starRingEnd ℂ).comp (τ j)) (by
    rintro (j | j) (k | k) e
    · exact congrArg _ (h e)
    · exact absurd e (cross j k)
    · exact absurd e.symm (cross k j)
    · exact congrArg _ (h ((starRingEnd ℂ).injective e))) v
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, RingHom.comp_apply, Complex.norm_conj] at this
  linarith
theorem auto_pow_X {m : Automorphism} (odd : Odd m.1) (g : ℕ) : (auto m ^ g) (RingSk.ofOk X) = RingSk.ofOk X ^ m.1 ^ g := by
  induction g with
  | zero => simp
  | succ g ih => rw [pow_succ', RingAut.mul_apply, ih, map_pow, (autos_held m odd).2.1, ← pow_mul, pow_succ']
theorem orbit_held : Orbit := fun σ => by
  have prim := prim_map σ (by norm_num) upX_prim
  have value (g : Fin 128) : after σ (auto (5, 0, 0, 0) ^ g.val) (RingSk.ofOk X) = σ (RingSk.ofOk X) ^ 5 ^ g.val := by
    rw [← map_pow, ← auto_pow_X (m := (5, 0, 0, 0)) (by decide)]; rfl
  have inj : Injective fun g : Fin 128 => after σ (auto (5, 0, 0, 0) ^ g.val) (RingSk.ofOk X) := fun g k e => by
    simp only [value] at e
    rw [pow_mod_of_pow_eq_one prim.pow_eq_one, pow_mod_of_pow_eq_one prim.pow_eq_one (5 ^ k.val)] at e
    exact (by decide +kernel : ∀ g k : Fin 128, 5 ^ g.val % 512 = 5 ^ k.val % 512 → g = k) g k
      (prim.pow_inj (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) e)
  refine ⟨fun v => paired (fun g : Fin 128 => after σ (auto (5, 0, 0, 0) ^ g.val)) inj (fun g k e => ?_) v, inj⟩
  rw [value, value, ← pow_add, prim.pow_eq_one_iff_dvd] at e
  exact (by decide +kernel : ∀ g k : Fin 128, ¬ 512 ∣ 5 ^ g.val + 5 ^ k.val) g k e
theorem spread_held : Spread := by
  refine ⟨Real.sqrt_le_iff.2 ⟨by norm_num [one], by norm_num [one]⟩, fun σ v => ?_⟩
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (size_nonneg v))
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  exact (single_le_sum (f := fun g : Fin 128 => ‖σ ((auto (5, 0, 0, 0) ^ g.val) (RingSk.element v))‖ ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ 0)).trans ((orbit_held σ).1 v)
end Graupel.Proof.Noise
