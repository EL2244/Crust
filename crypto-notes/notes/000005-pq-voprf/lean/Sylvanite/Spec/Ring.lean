import Mathlib
/-!
The rings `A[X]/(X^N + 1)`, their coefficient vectors, centred lifts, and the slot encoding.
-/
open Polynomial
namespace Sylvanite

/-- `A[X]/(X^N + 1)`. -/
abbrev Neg (A : Type) [CommRing A] (N : ℕ) := AdjoinRoot (X ^ N + 1 : A[X])

namespace Neg
variable {A B : Type} [CommRing A] [CommRing B] {N : ℕ}

/-- The class of `X`. -/
noncomputable abbrev x (A : Type) [CommRing A] (N : ℕ) : Neg A N := AdjoinRoot.root _

theorem x_pow (A : Type) [CommRing A] (N : ℕ) : x A N ^ N = -1 := by
  have h := AdjoinRoot.eval₂_root (X ^ N + 1 : A[X])
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at h
  exact eq_neg_of_add_eq_zero_left h

theorem monic [NeZero N] : (X ^ N + 1 : A[X]).Monic := by
  simpa using monic_X_pow_add_C (1 : A) (NeZero.ne N)

/-- The element with the given coefficients. -/
noncomputable def ofCoeff : (Fin N → A) →ₗ[A] Neg A N where
  toFun c := ∑ i, c i • x A N ^ (i : ℕ)
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.smul_sum, mul_smul]

/-- The reduced representative, of degree below `N`. -/
noncomputable def rep [NeZero N] : Neg A N →ₗ[A] A[X] := AdjoinRoot.modByMonicHom monic

theorem rep_mk [NeZero N] (f : A[X]) : rep (AdjoinRoot.mk _ f : Neg A N) = f %ₘ (X ^ N + 1) := rfl

theorem mk_rep [NeZero N] (a : Neg A N) : AdjoinRoot.mk _ (rep a) = a :=
  AdjoinRoot.mk_leftInverse monic a

theorem degree_rep [NeZero N] (a : Neg A N) : (rep a).degree < N := by
  nontriviality A
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective a
  have h : (X ^ N + 1 : A[X]).degree = N := by
    simpa using degree_X_pow_add_C (Nat.pos_of_ne_zero (NeZero.ne N)) (1 : A)
  rw [rep_mk, ← h]; exact degree_modByMonic_lt _ monic

theorem rep_x_pow [NeZero N] (i : Fin N) : rep (x A N ^ (i : ℕ)) = X ^ (i : ℕ) := by
  nontriviality A
  have h : (X ^ N + 1 : A[X]).degree = N := by
    simpa using degree_X_pow_add_C (Nat.pos_of_ne_zero (NeZero.ne N)) (1 : A)
  rw [x, ← AdjoinRoot.mk_X, ← map_pow, rep_mk, modByMonic_eq_self_iff monic, h, degree_X_pow]
  exact_mod_cast i.2

/-- Coefficients of the reduced representative. -/
noncomputable def coeff [NeZero N] : Neg A N ≃ₗ[A] (Fin N → A) where
  toFun a i := (rep a).coeff i
  map_add' a b := by funext i; simp
  map_smul' r a := by funext i; simp
  invFun := ofCoeff
  left_inv a := by
    have h : rep a = ∑ i : Fin N, C ((rep a).coeff i) * X ^ (i : ℕ) := by
      simp only [C_mul_X_pow_eq_monomial]
      rw [sum_fin (fun i c => monomial i c) (by simp) (degree_rep a), sum_monomial_eq]
    conv_rhs => rw [← mk_rep a, h]
    simp [ofCoeff, Algebra.smul_def]
  right_inv c := by
    funext j
    simp [ofCoeff, rep_x_pow, coeff_X_pow, Fin.val_inj]

theorem coeff_apply [NeZero N] (a : Neg A N) (i : Fin N) : coeff a i = (rep a).coeff i := rfl
@[simp] theorem coeff_ofCoeff [NeZero N] (c : Fin N → A) : coeff (ofCoeff c) = c :=
  coeff.apply_symm_apply c
@[simp] theorem ofCoeff_coeff [NeZero N] (a : Neg A N) : ofCoeff (coeff a) = a :=
  coeff.symm_apply_apply a

/-- Evaluation at a root `y` of `X^N + 1` in a ring `B`, along `f : A →+* B`. -/
noncomputable def evalAt (f : A →+* B) (y : B) (hy : y ^ N = -1) : Neg A N →+* B :=
  AdjoinRoot.lift f y (by simp [hy])

/-- Coefficientwise image along `f`; reduction modulo `q` is `map (Int.castRingHom (ZMod q))`. -/
noncomputable def map (f : A →+* B) : Neg A N →+* Neg B N :=
  evalAt ((AdjoinRoot.of _).comp f) (x B N) (x_pow B N)

/-- Reduction of integer coefficients into `B`. -/
noncomputable abbrev cast (B : Type) [CommRing B] : Neg ℤ N →+* Neg B N := map (Int.castRingHom B)

/-- The centred lift: coefficients in `(-q/2, q/2]`. -/
noncomputable def lift {q : ℕ} [NeZero N] (a : Neg (ZMod q) N) : Neg ℤ N :=
  ofCoeff fun i => (coeff a i).valMinAbs

/-- The subring `R_d → R_N`, `Y ↦ X^s`, for `N = s * d`. -/
noncomputable def incl {s d : ℕ} (h : N = s * d) : Neg A d →+* Neg A N :=
  evalAt (AdjoinRoot.of _) (x A N ^ s) (by rw [← pow_mul, ← h, x_pow])

/-- Position `i + s * k` of coefficient `k` of slot `i`. -/
def pos {s d : ℕ} (h : N = s * d) (i : Fin s) (k : Fin d) : Fin N :=
  ⟨i + s * k, by
    have := i.2; have := k.2
    calc (i : ℕ) + s * k < s + s * k := by omega
      _ = s * (k + 1) := by ring
      _ ≤ N := by rw [h]; gcongr; omega⟩

/-- Slot `i` of `a = ∑ X^i a_i(X^s)` is `a_i`. -/
noncomputable def slot {s d : ℕ} [NeZero N] (h : N = s * d) (a : Neg A N) (i : Fin s) : Neg A d :=
  ofCoeff fun k => coeff a (pos h i k)

/-- The element with the given slots. -/
noncomputable def ofSlots {s d : ℕ} (h : N = s * d) (a : Fin s → Neg A d) : Neg A N :=
  ∑ i : Fin s, x A N ^ (i : ℕ) * incl h (a i)

/-- Squared `l2` norm of the coefficients. -/
noncomputable def nsq [NeZero N] (a : Neg ℤ N) : ℤ := ∑ i, coeff a i ^ 2

/-- Squared `l2` norm of a vector of ring elements. -/
noncomputable def nsqV {ι : Type} [Fintype ι] [NeZero N] (v : ι → Neg ℤ N) : ℤ := ∑ i, nsq (v i)

/-- The complex embedding at `w`, for `w^N = -1`. -/
noncomputable abbrev emb (w : ℂ) (hw : w ^ N = -1) : Neg ℤ N →+* ℂ := evalAt (Int.castRingHom ℂ) w hw

end Neg
end Sylvanite
