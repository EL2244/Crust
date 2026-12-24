import Mathlib
/-! # Uniform masks and Shamir shares -/

section
open scoped ENNReal BigOperators
namespace Whiteout.Base.Sharing
noncomputable abbrev unif (A : Type*) [Fintype A] [Nonempty A] : PMF A := PMF.uniformOfFintype A

theorem unif_map_apply {A B : Type*} [Fintype A] [Nonempty A] [DecidableEq B] (f : A → B) (b : B) :
    ((unif A).map f) b = ((Finset.univ.filter fun a => f a = b).card : ℝ≥0∞) * (Fintype.card A : ℝ≥0∞)⁻¹ := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 3
  ext a
  simp [eq_comm]

theorem unif_map_add_hom {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    (f : A →+ B) (hf : Function.Surjective f) (x : B) :
    (unif A).map (fun a => x + f a) = unif B := by
  classical
  have hfib : ∀ b : B, (Finset.univ.filter fun a => x + f a = b).card
      = (Finset.univ.filter fun a => f a = 0).card := by
    intro b
    obtain ⟨a0, ha0⟩ := hf (b - x)
    refine Finset.card_bij (fun a _ => a - a0) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [map_sub, ha0, ← ha]; abel
    · intro a _ a' _ h
      exact sub_left_injective h
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine ⟨a + a0, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_add, ha, ha0]; abel
  have hcard : Fintype.card A = Fintype.card B * (Finset.univ.filter fun a => f a = 0).card := by
    rw [← Finset.card_univ (α := A),
      Finset.card_eq_sum_card_fiberwise (f := fun a => x + f a) (t := Finset.univ) (by simp)]
    simp only [hfib]
    simp
  have hk : (Finset.univ.filter fun a => f a = 0).card ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcard
    exact Fintype.card_ne_zero hcard
  ext b
  rw [unif_map_apply, hfib, PMF.uniformOfFintype_apply, hcard, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), mul_comm (_ : ℝ≥0∞)⁻¹, ← mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast hk) (by simp), one_mul]

end Whiteout.Base.Sharing
end

section
open scoped ENNReal BigOperators
open Polynomial
namespace Whiteout.Base.Sharing
section
variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
variable {ι : Type*} [DecidableEq ι] {d : ℕ}
def share (s : V) (a : Fin d → V) (y : F) : V := s + ∑ k : Fin d, y ^ (k.val + 1) • a k

def lam (S : Finset ι) (x : ι → F) (i : ι) (y : F) : F :=
  (∏ j ∈ S.erase i, (y - x j)) * (∏ j ∈ S.erase i, (x i - x j))⁻¹

theorem share_zero (s : V) (a : Fin d → V) : share s a (0 : F) = s := by
  simp [share]

theorem lam_eq_eval_basis (S : Finset ι) (x : ι → F) (i : ι) (y : F) :
    lam S x i y = (Lagrange.basis S x i).eval y := by
  simp only [lam, Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub, eval_X]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, mul_comm]

theorem sum_lam_pow (S : Finset ι) (x : ι → F) (hx : Set.InjOn x S) (y : F) (k : ℕ)
    (hk : k < S.card) : ∑ i ∈ S, lam S x i y * x i ^ k = y ^ k := by
  have h := Lagrange.eq_interpolate (s := S) (v := x) (f := (X ^ k : F[X])) hx
    (by rw [degree_X_pow]; exact_mod_cast hk)
  have h2 := congrArg (eval y) h
  rw [Lagrange.interpolate_apply, eval_finsetSum] at h2
  simp only [eval_pow, eval_X, eval_mul, eval_C] at h2
  rw [h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lam_eq_eval_basis, mul_comm]

theorem shamir_interpolate (S : Finset ι) (x : ι → F) (hx : Set.InjOn x S) (hS : d + 1 ≤ S.card)
    (s : V) (a : Fin d → V) (y : F) :
    ∑ i ∈ S, lam S x i y • share s a (x i) = share s a y := by
  simp only [share, smul_add, Finset.smul_sum, Finset.sum_add_distrib, smul_smul]
  congr 1
  · have := sum_lam_pow S x hx y 0 (by omega)
    simp only [pow_zero, mul_one] at this
    rw [← Finset.sum_smul, this, one_smul]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul, sum_lam_pow S x hx y (k.val + 1) (by have := k.isLt; omega)]

theorem shamir_reconstruct (S : Finset ι) (x : ι → F) (hx : Set.InjOn x S) (hS : d + 1 ≤ S.card)
    (s : V) (a : Fin d → V) :
    ∑ i ∈ S, lam S x i 0 • share s a (x i) = s := by
  rw [shamir_interpolate S x hx hS, share_zero]

def shareHom (C : Finset ι) (x : ι → F) : (Fin d → V) →+ (C → V) where
  toFun a := fun i => ∑ k : Fin d, x i ^ (k.val + 1) • a k
  map_zero' := by ext i; simp
  map_add' a b := by ext i; simp [smul_add, Finset.sum_add_distrib]

theorem shareHom_surjective (C : Finset ι) (x : ι → F) (hx : Set.InjOn x C)
    (h0 : ∀ i ∈ C, x i ≠ 0) (hC : C.card ≤ d) :
    Function.Surjective (shareHom (V := V) (d := d) C x) := by
  intro w
  refine ⟨fun k => ∑ i : C, ((Lagrange.basis C x i).coeff k.val * (x i)⁻¹) • w i, ?_⟩
  ext j
  have key : ∀ i : C, ∑ k : Fin d, x j ^ (k.val + 1) * ((Lagrange.basis C x i).coeff k.val * (x i)⁻¹)
      = if i = j then 1 else 0 := by
    intro i
    have hdeg : (Lagrange.basis C x i).natDegree < d := by
      rw [Lagrange.natDegree_basis hx i.2]
      have : 0 < C.card := Finset.card_pos.mpr ⟨i, i.2⟩
      omega
    have hev := eval_eq_sum_range' hdeg (x j)
    rw [Finset.sum_range] at hev
    have : ∑ k : Fin d, x j ^ (k.val + 1) * ((Lagrange.basis C x i).coeff k.val * (x i)⁻¹)
        = x j * (x i)⁻¹ * (Lagrange.basis C x i).eval (x j) := by
      rw [hev, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [this]
    split_ifs with hij
    · subst hij
      rw [Lagrange.eval_basis_self hx i.2, mul_one, mul_inv_cancel₀ (h0 i i.2)]
    · rw [Lagrange.eval_basis_of_ne (fun h => hij (Subtype.ext h)) j.2, mul_zero]
  show ∑ k : Fin d, x j ^ (k.val + 1) • ∑ i : C, ((Lagrange.basis C x i).coeff k.val * (x i)⁻¹) • w i = w j
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, key]
  simp

variable [Fintype V]

theorem shamir_privacy (C : Finset ι) (x : ι → F) (hx : Set.InjOn x C) (h0 : ∀ i ∈ C, x i ≠ 0)
    (hC : C.card ≤ d) (s : V) :
    (unif (Fin d → V)).map (fun a => fun i : C => share s a (x i)) = unif (C → V) :=
  unif_map_add_hom (shareHom C x) (shareHom_surjective C x hx h0 hC) (fun _ => s)

end
section
instance factPrimeQ : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩

end
end Whiteout.Base.Sharing
end
