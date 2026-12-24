import Graupel.Proof.BindRoots
import Graupel.Statement.Circuit.LastStage
noncomputable section
namespace Graupel.Proof.Noise.Walk
open Finset Graupel.Proof.Rows
open Graupel (RQ)
open Graupel.RingOk (X X_prim)
open Graupel (junk)

def values2 : RingOk →+ EuclideanSpace ℂ (RingOk →+* ℂ) where
  toFun x := WithLp.toLp 2 fun σ => σ x
  map_zero' := by ext σ; simp
  map_add' x y := by ext σ; simp
theorem values2_sq (x : RingOk) : ‖values2 x‖ ^ 2 = ∑ σ : RingOk →+* ℂ, ‖σ x‖ ^ 2 := EuclideanSpace.norm_sq_eq _
abbrev mk : RingOk →+* RQ := Ideal.Quotient.mk _
def Beside (h : Hidden) (c : RQ × RQ) (y : RQ) (B : ℝ) : Prop := ∃ e, c.1 + c.2 * mk h.S2 = y + mk e ∧ ‖values2 e‖ ≤ B
variable {h : Hidden} {c d : RQ × RQ} {y z : RQ} {A B : ℝ}
theorem close_iff (hB : 0 ≤ B) : Close h c y B ↔ Beside h c y B := by
  simp only [Close, finsum_eq_sum_of_fintype, ← values2_sq, sq_le_sq₀ (norm_nonneg _) hB]
  exact ⟨fun ⟨e, a⟩ => ⟨_, a⟩, fun ⟨e, a⟩ => by obtain ⟨v, rfl⟩ := RingOk.element_bijective.2 e; exact ⟨v, a⟩⟩
theorem Beside.mono (H : Beside h c y A) (e : y = z) (le : A ≤ B) : Beside h c z B :=
  H.imp fun _ a => ⟨e ▸ a.1, a.2.trans le⟩
theorem Beside.add (H : Beside h c y A) (K : Beside h d z B) : Beside h (c + d) (y + z) (A + B) := by
  obtain ⟨e, a, b⟩ := H; obtain ⟨e', a', b'⟩ := K
  exact ⟨e + e', by rw [map_add, Prod.fst_add, Prod.snd_add]; linear_combination a + a',
    by rw [map_add]; exact norm_add_le_of_le b b'⟩
theorem beside_const (h : Hidden) (y : RQ) : Beside h (y, 0) y 0 := ⟨0, by simp, by simp⟩
theorem Beside.smul (H : Beside h c y B) {a : RingOk} (hA : 0 ≤ A) (ha : ∀ σ : RingOk →+* ℂ, ‖σ a‖ ≤ A) :
    Beside h (mk a • c) (mk a * y) (A * B) := by
  obtain ⟨e, p, b⟩ := H
  refine ⟨a * e, by rw [map_mul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul]; linear_combination mk a * p,
    le_trans (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_) (mul_le_mul_of_nonneg_left b hA)⟩
  rw [mul_pow, values2_sq, values2_sq, mul_sum]
  refine sum_le_sum fun σ _ => ?_
  rw [map_mul, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha σ) 2) (sq_nonneg _)
theorem beside_sum {ι : Type} (s : Finset ι) {c : ι → RQ × RQ} {y : ι → RQ} {B : ι → ℝ}
    (H : ∀ i ∈ s, Beside h (c i) (y i) (B i)) : Beside h (∑ i ∈ s, c i) (∑ i ∈ s, y i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact beside_const h 0
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, sum_insert ha]
    exact (H a (mem_insert_self ..)).add (ih fun i hi => H i (mem_insert_of_mem hi))
theorem norm_X (σ : RingOk →+* ℂ) (n : ℕ) : ‖σ (X ^ n)‖ = 1 := by
  rw [map_pow, norm_pow, Complex.norm_eq_one_of_pow_eq_one (n := 512) (by rw [← map_pow, X_prim.pow_eq_one, map_one])
    (by norm_num), one_pow]

theorem X_half : X ^ 256 = -1 := (X_prim.pow (by norm_num) (show 512 = 256 * 2 by norm_num)).eq_neg_one_of_two_right
theorem pow_mem {S : Submodule ℤ RingOk} {a b : ℕ} (h : X ^ a ∈ S) (e : b % 256 = a) : X ^ b ∈ S := by
  rw [← Nat.div_add_mod b 256, pow_add, pow_mul, X_half, e]
  rcases neg_one_pow_eq_or RingOk (b / 256) with s | s <;> simpa [s] using h
def junky : Submodule ℤ RingOk := .span ℤ (Set.range fun n : Fin 15 => X ^ (16 * (n.val + 1)))
theorem pow_junky {b : ℕ} (h16 : b % 16 = 0) (h256 : b % 256 ≠ 0) : X ^ b ∈ junky :=
  pow_mem (Submodule.subset_span ⟨⟨b % 256 / 16 - 1, by omega⟩, rfl⟩) (by simp only; omega)
theorem junk_of {a b : RingOk} (h : a - b ∈ junky) : ∃ J, mk a = mk b + junk J := by
  obtain ⟨J, hJ⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 h
  exact ⟨J, by rw [junk, hJ, ← map_add]; simp⟩

theorem sum_lanes {M : Type} [AddCommMonoid M] (f : Fin 256 → M) :
    ∑ j : Fin 16, ∑ i : Fin 256 with i.val % 16 = j.val, f i = ∑ i, f i := by
  rw [← sum_fiberwise univ (fun i : Fin 256 => (⟨i.val % 16, by omega⟩ : Fin 16)) f]
  simp only [Fin.ext_iff]
theorem lane_junk (g : Fin 256 → ℤ) (j : Fin 16) (i : Fin 256) (hi : i.val % 16 = j.val) :
    X ^ (512 + j.val - i.val) * ∑ n : Fin 16, g ⟨16 * n + j, by omega⟩ • X ^ (16 * n.val) - g i ∈ junky := by
  have one : (g i : RingOk) = ∑ n : Fin 16, if n = ⟨i / 16, by omega⟩ then (g i : RingOk) else 0 := by simp
  rw [one, mul_sum, ← sum_sub_distrib]
  refine Submodule.sum_mem _ fun n _ => ?_
  rw [mul_smul_comm, ← pow_add]
  split_ifs with e
  · have : n.val = i / 16 := congrArg Fin.val e
    rw [show 512 + j.val - i.val + 16 * n.val = 512 by omega, X_prim.pow_eq_one,
      show (⟨16 * n + j, by omega⟩ : Fin 256) = i from Fin.ext (by simp only; omega)]
    simp
  · have : n.val ≠ i / 16 := fun e' => e (Fin.ext e')
    rw [sub_zero]
    exact Submodule.smul_mem _ _ (pow_junky (by omega) (by omega))
theorem dot_beside {U : Fin 16 → RQ × RQ} (g v : Fin 256 → ℤ)
    (H : ∀ j : Fin 16, Beside h (U j) (mk (∑ n : Fin 16, g ⟨16 * n + j, by omega⟩ • X ^ (16 * n.val))) B) :
    ∃ J, Beside h (dot v U) ((∑ i, v i * g i : ℤ) + junk J) ((∑ i, |v i| : ℤ) * B) := by
  have size (j : Fin 16) (σ : RingOk →+* ℂ) : ‖σ (∑ i : Fin 256 with i.val % 16 = j.val, v i • X ^ (512 + j.val - i.val))‖ ≤
      ∑ i : Fin 256 with i.val % 16 = j.val, (|v i| : ℝ) := by
    rw [map_sum]
    exact norm_sum_le_of_le _ fun i _ => by rw [zsmul_eq_mul, map_mul, norm_mul, norm_X, mul_one, map_intCast, Complex.norm_intCast]
  obtain ⟨J, hJ⟩ := junk_of (a := ∑ j : Fin 16, (∑ i : Fin 256 with i.val % 16 = j.val, v i • X ^ (512 + j.val - i.val)) *
      ∑ n : Fin 16, g ⟨16 * n + j, by omega⟩ • X ^ (16 * n.val)) (b := (∑ i, v i * g i : ℤ)) (by
    rw [Int.cast_sum, ← sum_lanes, ← sum_sub_distrib]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [sum_mul, ← sum_sub_distrib]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [smul_mul_assoc, Int.cast_mul, ← zsmul_eq_mul, ← smul_sub]
    exact Submodule.smul_mem _ _ (lane_junk g j i (mem_filter.1 hi).2))
  refine ⟨J, (beside_sum univ fun j _ => (H j).smul (by positivity) (size j)).mono ?_ (le_of_eq ?_)⟩
  · rw [← map_intCast mk, ← hJ, map_sum]; simp only [map_mul]
  · rw [← sum_mul, sum_lanes fun i => (|v i| : ℝ)]; push_cast; rfl
theorem dot_held : Dot := fun h U g v B hB H => (dot_beside g v fun j => (close_iff hB).1 (H j)).imp fun _ =>
  (close_iff (mul_nonneg (by exact_mod_cast sum_nonneg fun i _ => abs_nonneg (v i)) hB)).2
end Graupel.Proof.Noise.Walk
