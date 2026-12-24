import Whiteout.Proof.Base.Types
import Whiteout.Proof.Smoothing.Bound
import Whiteout.Hints.Calls
import Whiteout.Hints.Invariant
/-! # The slots bound the matrices -/

section
open scoped BigOperators Matrix ComplexConjugate
namespace Whiteout.Base.Ring
noncomputable def om : ℂ := Complex.exp (2 * Real.pi * Complex.I / (512 : ℕ))
theorem om_prim : IsPrimitiveRoot om 512 := Complex.isPrimitiveRoot_exp 512 (by norm_num)
theorem om_ne : om ≠ 0 := Complex.exp_ne_zero _
theorem om_norm : ‖om‖ = 1 := om_prim.norm'_eq_one (by norm_num)
theorem om_conj : conj om = om⁻¹ := (Complex.inv_eq_conj om_norm).symm

theorem om_256 : om ^ 256 = -1 := by
  have h : IsPrimitiveRoot (om ^ 256) 2 := om_prim.pow (by norm_num) (by norm_num)
  exact h.eq_neg_one_of_two_right
noncomputable def zz (j : ℕ) : ℂ := om ^ (2 * j + 1)

theorem zz_pow (j : ℕ) : zz j ^ 256 = -1 := by
  unfold zz
  rw [← pow_mul, mul_comm, pow_mul, om_256]
  exact Odd.neg_one_pow ⟨j, rfl⟩

theorem orth (k l : Fin 256) :
    ∑ j ∈ Finset.range 256, zz j ^ (k : ℕ) * conj (zz j ^ (l : ℕ)) = if k = l then 256 else 0 := by
  have e : ∀ j, zz j ^ (k : ℕ) * conj (zz j ^ (l : ℕ)) =
      (om ^ (k : ℕ) * om⁻¹ ^ (l : ℕ)) * ((om ^ (k : ℕ) * om⁻¹ ^ (l : ℕ)) ^ 2) ^ j := by
    intro j
    unfold zz
    rw [map_pow, map_pow, om_conj]
    ring
  simp only [e]
  rw [← Finset.mul_sum]
  split_ifs with h
  · subst h
    have : om ^ (k : ℕ) * om⁻¹ ^ (k : ℕ) = 1 := by rw [← mul_pow, mul_inv_cancel₀ om_ne, one_pow]
    rw [this]; simp
  · set r := (om ^ (k : ℕ) * om⁻¹ ^ (l : ℕ)) ^ 2 with hr
    have h512 : om ^ 512 = 1 := om_prim.pow_eq_one
    have h1 : r ^ 256 = 1 := by
      have : r ^ 256 = (om ^ 512) ^ (k : ℕ) * ((om ^ 512)⁻¹) ^ (l : ℕ) := by
        rw [hr, ← inv_pow]; ring
      rw [this, h512]; simp
    have h2 : r ≠ 1 := by
      intro h'
      have h3 : om ^ (2 * (k : ℕ)) = om ^ (2 * (l : ℕ)) := by
        have : r * om ^ (2 * (l : ℕ)) = om ^ (2 * (k : ℕ)) * (om⁻¹ * om) ^ (2 * (l : ℕ)) := by
          rw [hr]; ring
        rw [inv_mul_cancel₀ om_ne, one_pow, mul_one, h', one_mul] at this
        exact this.symm
      have := om_prim.pow_inj (by have := k.2; omega) (by have := l.2; omega) h3
      exact h (Fin.ext (by omega))
    have h4 := geom_sum_mul r 256
    rw [h1, sub_self] at h4
    rw [(mul_eq_zero.1 h4).resolve_right (sub_ne_zero.2 h2), mul_zero]
noncomputable def ev (x : Fin 256 → ℝ) (ζ : ℂ) : ℂ := ∑ k : Fin 256, (x k : ℂ) * ζ ^ (k : ℕ)

theorem parseval (x : Fin 256 → ℝ) :
    ∑ j ∈ Finset.range 256, ‖ev x (zz j)‖ ^ 2 = 256 * ∑ k, x k ^ 2 := by
  apply Complex.ofReal_injective
  have e : ∀ j, ((‖ev x (zz j)‖ ^ 2 : ℝ) : ℂ) =
      ∑ k : Fin 256, ∑ l : Fin 256, (x k : ℂ) * x l * (zz j ^ (k : ℕ) * conj (zz j ^ (l : ℕ))) := by
    intro j
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ev, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, Complex.conj_ofReal]; ring
  rw [Complex.ofReal_sum, Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ← map_pow, orth]
  rw [Finset.sum_eq_single k]
  · simp; ring
  · intro l _ hl; simp [Ne.symm hl]
  · simp
def cR (c : Fin 256 → ℤ) : Fin 256 → ℝ := fun k => c k

theorem ev_rmul (a x : Fin 256 → ℝ) {ζ : ℂ} (h : ζ ^ 256 = -1) :
    ev (Negacyclic.rmul a x) ζ = ev a ζ * ev x ζ := by
  have := Negacyclic.rmul_eval ζ h (fun k => (a k : ℂ)) (fun k => (x k : ℂ))
  unfold ev
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [Negacyclic.rmul, Matrix.mulVec, dotProduct, Negacyclic.nega]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem spec_eq (c : Fin 256 → ℤ) (ζ : ℂ) : specAt c ζ = ‖ev (cR c) ζ‖ ^ 2 := by
  simp [specAt, ev, cR]

theorem spec_conj (c : Fin 256 → ℤ) (ζ : ℂ) : specAt c (conj ζ) = specAt c ζ := by
  unfold specAt
  rw [← Complex.norm_conj (∑ k : Fin 256, (c k : ℂ) * ζ ^ (k : ℕ))]
  simp [map_sum]

theorem root_im {ζ : ℂ} (h : ζ ^ 256 = -1) : ζ.im ≠ 0 := by
  intro h0
  have e : ζ = (ζ.re : ℂ) := Complex.ext (by simp) (by simp [h0])
  rw [e] at h
  have h' : ζ.re ^ 256 = -1 := by exact_mod_cast h
  have : 0 ≤ ζ.re ^ 256 := Even.pow_nonneg (by decide) _
  linarith

section
variable {M : Type} [Fintype M] (w : M → ℝ) (c : M → Fin 256 → ℤ) (B : ℝ)
  (hB : ∀ ζ, Slot ζ → ∑ m, w m * specAt (c m) ζ ≤ B)
include hB

theorem all_roots {ζ : ℂ} (h : ζ ^ 256 = -1) : ∑ m, w m * specAt (c m) ζ ≤ B := by
  rcases lt_or_gt_of_ne (root_im h) with h0 | h0
  · have := hB (conj ζ) ⟨by rw [← map_pow, h]; simp, by simpa using h0⟩
    simpa only [spec_conj] using this
  · exact hB ζ ⟨h, h0⟩

theorem core (x : Fin 256 → ℝ) :
    ∑ m, w m * ∑ k, Negacyclic.rmul (cR (c m)) x k ^ 2 ≤ B * ∑ k, x k ^ 2 := by
  have key : 256 * ∑ m, w m * ∑ k, Negacyclic.rmul (cR (c m)) x k ^ 2 ≤ 256 * (B * ∑ k, x k ^ 2) := by
    calc 256 * ∑ m, w m * ∑ k, Negacyclic.rmul (cR (c m)) x k ^ 2
        = ∑ m, ∑ j ∈ Finset.range 256, w m * specAt (c m) (zz j) * ‖ev x (zz j)‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [mul_left_comm, ← parseval, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ev_rmul _ _ (zz_pow j), norm_mul, spec_eq]; ring
      _ = ∑ j ∈ Finset.range 256, (∑ m, w m * specAt (c m) (zz j)) * ‖ev x (zz j)‖ ^ 2 := by
          rw [Finset.sum_comm]; simp only [Finset.sum_mul]
      _ ≤ ∑ j ∈ Finset.range 256, B * ‖ev x (zz j)‖ ^ 2 :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (all_roots w c B hB (zz_pow j)) (by positivity)
      _ = 256 * (B * ∑ k, x k ^ 2) := by rw [← Finset.mul_sum, parseval]; ring
  linarith

theorem core_blk {R : Type} [Fintype R] [DecidableEq R] (d : ℝ) (hd : 0 ≤ d) (x : R × Fin 256 → ℝ) :
    ∑ m, w m * ∑ p, d * (bd (cR (c m)) *ᵥ x) p ^ 2 ≤ B * ∑ p, d * x p ^ 2 := by
  simp only [bd_mulVec, Fintype.sum_prod_type, ← Finset.mul_sum]
  have h : ∑ m, w m * ∑ r : R, ∑ k, Negacyclic.rmul (cR (c m)) (fun j => x (r, j)) k ^ 2
      ≤ B * ∑ r : R, ∑ k, x (r, k) ^ 2 := by
    simp only [Finset.mul_sum (s := (Finset.univ : Finset R))]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun r _ => core w c B hB fun j => x (r, j)
  have := mul_le_mul_of_nonneg_left h hd
  rw [Finset.mul_sum] at this
  calc _ = ∑ m, d * (w m * ∑ r : R, ∑ k, Negacyclic.rmul (cR (c m)) (fun j => x (r, j)) k ^ 2) :=
        Finset.sum_congr rfl fun m _ => by ring
    _ ≤ _ := this
    _ = _ := by ring

end

theorem bd_map {R : Type} [DecidableEq R] (a : Fin 256 → ℤ) :
    (bd (R := R) a).map (Int.cast : ℤ → ℝ) = bd (cR a) := by
  ext p p'
  simp only [Matrix.map_apply, bd, Negacyclic.nega, cR]
  split_ifs <;> simp

theorem mulZ_map (a : Fin 256 → ℤ) :
    (mulZ a).map (Int.cast : ℤ → ℝ) = Matrix.fromBlocks (bd (cR a)) 0 0 (bd (cR a)) := by
  rw [mulZ, Matrix.fromBlocks_map, bd_map, bd_map, Matrix.map_zero _ Int.cast_zero,
    Matrix.map_zero _ Int.cast_zero]

theorem quad {ι : Type} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℝ) (d x : ι → ℝ) :
    x ⬝ᵥ ((Cᵀ * Matrix.diagonal d * C) *ᵥ x) = ∑ i, d i * (C *ᵥ x) i ^ 2 := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem slot_psd {M : Type} [Fintype M] (w : M → ℝ) (hw : ∀ m, 0 ≤ w m) (c : M → Fin 256 → ℤ) (B : ℝ)
    (hB : ∀ ζ, Slot ζ → ∑ m, w m * specAt (c m) ζ ≤ B) (s1 s2 : ℝ) :
    (B • Matrix.diagonal (fun i : Ix => 1 / blk s1 s2 i ^ 2) -
      ∑ m, w m • (((mulZ (c m)).map (Int.cast : ℤ → ℝ))ᵀ *
        Matrix.diagonal (fun i : Ix => 1 / blk s1 s2 i ^ 2) *
        (mulZ (c m)).map (Int.cast : ℤ → ℝ))).PosSemidef := by
  have _ := hw
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_sum,
      Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]
  · rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, Matrix.sum_mulVec, dotProduct_sum]
    simp only [Matrix.smul_mulVec, dotProduct_smul, quad, smul_eq_mul]
    have e0 : x ⬝ᵥ (Matrix.diagonal (fun i : Ix => 1 / blk s1 s2 i ^ 2) *ᵥ x) =
        ∑ i, 1 / blk s1 s2 i ^ 2 * x i ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e0]
    have h1 := core_blk w c B hB (1 / s1 ^ 2) (by positivity) (fun p => x (.inl p))
    have h2 := core_blk w c B hB (1 / s2 ^ 2) (by positivity) (fun p => x (.inr p))
    have e : ∀ m, ∑ i, 1 / blk s1 s2 i ^ 2 * ((mulZ (c m)).map (Int.cast : ℤ → ℝ) *ᵥ x) i ^ 2 =
        ∑ p, 1 / s1 ^ 2 * (bd (cR (c m)) *ᵥ fun p => x (.inl p)) p ^ 2 +
        ∑ p, 1 / s2 ^ 2 * (bd (cR (c m)) *ᵥ fun p => x (.inr p)) p ^ 2 := by
      intro m
      rw [mulZ_map, Matrix.fromBlocks_mulVec, Fintype.sum_sum_type, Matrix.zero_mulVec,
        Matrix.zero_mulVec, add_zero, zero_add]
      rfl
    have e' : ∑ i, 1 / blk s1 s2 i ^ 2 * x i ^ 2 =
        ∑ p, 1 / s1 ^ 2 * x (.inl p) ^ 2 + ∑ p, 1 / s2 ^ 2 * x (.inr p) ^ 2 := by
      rw [Fintype.sum_sum_type]; rfl
    simp only [e, e', mul_add, Finset.sum_add_distrib]
    linarith

end Whiteout.Base.Ring
end

section
open MeasureTheory
open scoped BigOperators Matrix
namespace Whiteout.Base.Ring
variable {N : ℕ}
def ptOf (N : ℕ) (i : Fin N) : Negacyclic.Fq := ((i.1 + 1 : ℕ) : Negacyclic.Fq)

theorem ptOf_val (hN : N < Negacyclic.Q) (i : Fin N) : (ptOf N i).val = i.1 + 1 :=
  ZMod.val_cast_of_lt (by have := i.2; omega)

theorem ptOf_inj (hN : N < Negacyclic.Q) : Function.Injective (ptOf N) := fun i j h => by
  have := congrArg ZMod.val h
  rw [ptOf_val hN, ptOf_val hN] at this
  exact Fin.ext (by omega)

theorem ptOf_ne (hN : N < Negacyclic.Q) (i : Fin N) : ptOf N i ≠ 0 := fun h => by
  have := congrArg ZMod.val h
  rw [ptOf_val hN, ZMod.val_zero] at this
  omega

theorem Dpmf_toMeasure (s1 s2 : ℝ) (h1 : 0 < s1) (h2 : 0 < s2) :
    (Dpmf s1 s2 h1 h2).toMeasure = AdaptiveHints.Proof.D (blk s1 s2) 0 := by
  have := AdaptiveHints.Proof.isProbabilityMeasure_D (s := blk s1 s2) (Smoothing.blocks_pos h1 h2) 0
  exact Measure.toPMF_toMeasure _

end Whiteout.Base.Ring
end

section
namespace Whiteout.Base.Ring

theorem widths_of {p g : ℝ} (hp : 0 < p) (hg : 0 < g) (h : 9 * (p ^ 2 + g ^ 2) ≤ p ^ 4) :
    AdaptiveHints.Proof.Rounded.Widths p g (√(p ^ 2 * g ^ 2 / (p ^ 2 + g ^ 2))) (√(p ^ 4 / (p ^ 2 + g ^ 2))) ∧
      3 ≤ √(p ^ 4 / (p ^ 2 + g ^ 2)) := by
  refine ⟨⟨hp, hg, by positivity, by positivity, ?_, ?_⟩, ?_⟩
  · rw [Real.sq_sqrt (by positivity)]; field_simp; ring
  · rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp; ring
  · apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (by positivity)]; linarith

end Whiteout.Base.Ring
end
