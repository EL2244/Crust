import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Lemmas.Smoothing.Avg

open scoped BigOperators Matrix ComplexConjugate ComplexOrder Classical

set_option linter.unusedSectionVars false

namespace Rime.Lemmas.Binding.Ring
open Rime.Lemmas.GadgetBinding
open Common.Smoothing (nega rmul rmul_eval)
open Common.Smoothing (blocks)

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
    ev (rmul a x) ζ = ev a ζ * ev x ζ := by
  have := rmul_eval ζ h (fun k => (a k : ℂ)) (fun k => (x k : ℂ))
  unfold ev
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [rmul, Matrix.mulVec, dotProduct, nega]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem ev_sum {I : Type} [Fintype I] (y : I → Fin 256 → ℝ) (ζ : ℂ) :
    ev (fun k => ∑ i, y i k) ζ = ∑ i, ev (y i) ζ := by
  unfold ev
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  rw [Finset.sum_mul]

section general
variable {Cl Kt : Type} [Fintype Cl] [DecidableEq Cl] [Fintype Kt] [DecidableEq Kt]

theorem qf (U : Matrix Cl Kt ℂ) (lam : ℝ) (h : ((lam : ℂ) • (1 : Matrix Cl Cl ℂ) - U * Uᴴ).PosSemidef)
    (x : Cl → ℂ) : ∑ a, ‖∑ i, U i a * x i‖ ^ 2 ≤ lam * ∑ i, ‖x i‖ ^ 2 := by
  have h0 := h.dotProduct_mulVec_nonneg (star x)
  have e : star (star x) ⬝ᵥ (((lam : ℂ) • (1 : Matrix Cl Cl ℂ) - U * Uᴴ) *ᵥ star x)
      = ((lam * ∑ i, ‖x i‖ ^ 2 - ∑ a, ‖∑ i, U i a * x i‖ ^ 2 : ℝ) : ℂ) := by
    rw [star_star, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    push_cast
    congr 1
    · simp only [dotProduct, Pi.smul_apply, Pi.star_apply, smul_eq_mul, Finset.mul_sum,
        ← Complex.mul_conj', RCLike.star_def]
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp only [dotProduct]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Complex.mul_conj']
      congr 1
      · simp only [Matrix.vecMul, dotProduct]
        exact Finset.sum_congr rfl fun i _ => by ring
      · simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  rw [e, Complex.zero_le_real] at h0
  linarith

noncomputable def slotM (P : Kt → Cl → Fin 256 → ℤ) (ζ : ℂ) : Matrix Cl Kt ℂ := fun i a => ev (cR (P a i)) ζ

def SpecOk (P : Kt → Cl → Fin 256 → ℤ) (lam : ℝ) : Prop :=
  ∀ ζ : ℂ, ζ ^ 256 = -1 → ((lam : ℂ) • (1 : Matrix Cl Cl ℂ) - slotM P ζ * (slotM P ζ)ᴴ).PosSemidef

theorem row_bound {P : Kt → Cl → Fin 256 → ℤ} {lam : ℝ} (h : SpecOk P lam) (x : Cl → Fin 256 → ℝ) :
    ∑ a, ∑ k, (∑ i, rmul (cR (P a i)) (x i) k) ^ 2 ≤ lam * ∑ i, ∑ k, x i k ^ 2 := by
  have key : 256 * ∑ a, ∑ k, (∑ i, rmul (cR (P a i)) (x i) k) ^ 2 ≤ 256 * (lam * ∑ i, ∑ k, x i k ^ 2) := by
    calc 256 * ∑ a, ∑ k, (∑ i, rmul (cR (P a i)) (x i) k) ^ 2
        = ∑ a, ∑ j ∈ Finset.range 256, ‖∑ i, slotM P (zz j) i a * ev (x i) (zz j)‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← parseval fun k => ∑ i, rmul (cR (P a i)) (x i) k]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ev_sum]
          simp only [ev_rmul _ _ (zz_pow j), slotM]
      _ ≤ ∑ j ∈ Finset.range 256, lam * ∑ i, ‖ev (x i) (zz j)‖ ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_le_sum fun j _ => qf _ lam (h _ (zz_pow j)) _
      _ = 256 * (lam * ∑ i, ∑ k, x i k ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [parseval, ← Finset.mul_sum]
          ring
  linarith

theorem blk_bound {P : Kt → Cl → Fin 256 → ℤ} {lam : ℝ} (h : SpecOk P lam) {R : Type} [Fintype R]
    {v : ℝ} (hv : 0 < v) (x : Cl → R × Fin 256 → ℝ) :
    ∑ a, ∑ p : R × Fin 256, v⁻¹ * (∑ i, rmul (cR (P a i)) (fun j => x i (p.1, j)) p.2) ^ 2
      ≤ ∑ i, ∑ p, lam / v * x i p ^ 2 := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset Cl))]
  refine Finset.sum_le_sum fun r _ => ?_
  have := mul_le_mul_of_nonneg_left (row_bound h fun i j => x i (r, j)) (inv_pos.2 hv).le
  simp only [← Finset.mul_sum]
  calc _ ≤ _ := this
    _ = _ := by ring

theorem quad {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (C : Matrix κ ι ℝ) (d : κ → ℝ) (x : ι → ℝ) :
    x ⬝ᵥ ((Cᵀ * Matrix.diagonal d * C) *ᵥ x) = ∑ i, d i * (C *ᵥ x) i ^ 2 := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem nega_cast (a : Fin 256 → ℤ) (i j : Fin 256) : ((nega a i j : ℤ) : ℝ) = nega (cR a) i j := by
  simp only [nega, cR]; split_ifs <;> simp

end general

end Rime.Lemmas.Binding.Ring
