import Mathlib

namespace Aggregate.Circuit.ListBound
open Polynomial

noncomputable def degZ {A : Type*} [CommRing A] (f : A[X][X]) : ℕ := (Bivariate.swap f).natDegree

theorem coeff_swap {A : Type*} [CommRing A] (f : A[X][X]) (i j : ℕ) :
    ((Bivariate.swap f).coeff i).coeff j = (f.coeff j).coeff i := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
    | monomial k r =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      split_ifs <;> simp_all [coeff_monomial]

theorem degZ_le_iff {A : Type*} [CommRing A] (f : A[X][X]) (h : ℕ) :
    degZ f ≤ h ↔ ∀ j, (f.coeff j).natDegree ≤ h := by
  unfold degZ
  simp only [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro H j N hN
    rw [← coeff_swap, H N hN, coeff_zero]
  · intro H N hN
    ext j
    rw [coeff_swap, H j N hN, coeff_zero]

theorem natDegree_coeff_le_degZ {A : Type*} [CommRing A] (f : A[X][X]) (j : ℕ) :
    (f.coeff j).natDegree ≤ degZ f := (degZ_le_iff f _).1 le_rfl j

theorem degZ_mul {A : Type*} [CommRing A] [IsDomain A] {f g : A[X][X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    degZ (f * g) = degZ f + degZ g := by
  unfold degZ
  rw [map_mul, natDegree_mul] <;> simpa

theorem degZ_mul_le {A : Type*} [CommRing A] (f g : A[X][X]) :
    degZ (f * g) ≤ degZ f + degZ g := by
  unfold degZ; rw [map_mul]; exact natDegree_mul_le

theorem degZ_pow_le {A : Type*} [CommRing A] (f : A[X][X]) (n : ℕ) :
    degZ (f ^ n) ≤ n * degZ f := by
  unfold degZ; rw [map_pow]; exact natDegree_pow_le

theorem degZ_add_le {A : Type*} [CommRing A] (f g : A[X][X]) :
    degZ (f + g) ≤ max (degZ f) (degZ g) := by
  unfold degZ; rw [map_add]; exact natDegree_add_le _ _

theorem degZ_sub_le {A : Type*} [CommRing A] (f g : A[X][X]) :
    degZ (f - g) ≤ max (degZ f) (degZ g) := by
  unfold degZ; rw [map_sub]; exact natDegree_sub_le _ _

theorem degZ_C_le {A : Type*} [CommRing A] (c : A[X]) : degZ (C c : A[X][X]) ≤ c.natDegree := by
  rw [degZ_le_iff]; intro j; rw [coeff_C]; split_ifs <;> simp

theorem degZ_derivative_le {A : Type*} [CommRing A] (f : A[X][X]) :
    degZ (derivative f) ≤ degZ f := by
  rw [degZ_le_iff]; intro j; rw [coeff_derivative]
  refine natDegree_mul_le.trans ?_
  have : ((j : A[X]) + 1).natDegree = 0 := by
    have : ((j : A[X]) + 1) = C ((j : A) + 1) := by simp
    rw [this, natDegree_C]
  rw [this]; simpa using natDegree_coeff_le_degZ f (j + 1)

noncomputable def atX {F : Type*} [Field F] (x₀ : F) (R : F[X][X][X]) : F[X][X] :=
  R.map (mapRingHom (evalRingHom x₀))

theorem natDegree_atX_le {F : Type*} [Field F] (x₀ : F) (R : F[X][X][X]) :
    (atX x₀ R).natDegree ≤ R.natDegree := natDegree_map_le

theorem degZ_atX_le {F : Type*} [Field F] (x₀ : F) (R : F[X][X][X]) :
    degZ (atX x₀ R) ≤ degZ R := by
  rw [degZ_le_iff]; intro j
  unfold atX; rw [coeff_map]
  exact natDegree_map_le.trans (natDegree_coeff_le_degZ R j)

theorem eval_evalEval {F : Type*} [Field F] (x₀ z : F) (P : F[X]) (R : F[X][X][X]) :
    (evalEval (C z) P R).eval x₀ = evalEval z (P.eval x₀) (atX x₀ R) := by
  have := map_mapRingHom_evalEval (f := evalRingHom x₀) (p := R) (C z) P
  simpa [atX] using this.symm

noncomputable def uZ {F ι : Type*} [Field F] (u : ℕ → ι → F) (l : ℕ) (x : ι) : F[X] :=
  ∑ j ∈ Finset.range (l + 1), C (u j x) * X ^ j

theorem natDegree_uZ_le {F ι : Type*} [Field F] (u : ℕ → ι → F) (l : ℕ) (x : ι) :
    (uZ u l x).natDegree ≤ l := by
  unfold uZ
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by simpa [Nat.lt_succ_iff] using hj)

theorem eval_uZ {F ι : Type*} [Field F] (u : ℕ → ι → F) (l : ℕ) (x : ι) (z : F) :
    (uZ u l x).eval z = ∑ j ∈ Finset.range (l + 1), z ^ j * u j x := by
  unfold uZ
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm]

def InCode {F ι : Type*} [Field F] (ω : ι → F) (D : ℕ) (S : Finset ι) (f : ι → F) : Prop :=
  ∃ p : F[X], p.natDegree ≤ D ∧ ∀ x ∈ S, p.eval (ω x) = f x

def Exceptional {F ι : Type*} [Field F] (ω : ι → F) (D A l : ℕ) (u : ℕ → ι → F) (z : F) : Prop :=
  ∃ S : Finset ι, A ≤ S.card ∧
    InCode ω D S (fun x => ∑ j ∈ Finset.range (l + 1), z ^ j * u j x) ∧
    ¬ ∀ j ≤ l, InCode ω D S (u j)

end Aggregate.Circuit.ListBound
