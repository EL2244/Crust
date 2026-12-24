import Mathlib
import Freshet.Statement.Locks
/-! # Polynomials behind rows, Lagrange bases and the vanishing polynomial

Rows are coefficient arrays, and the proofs read them as polynomials of Mathlib. -/
open Finset Polynomial
open scoped BigOperators
set_option linter.unusedSectionVars false
namespace Freshet.Locks

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {Party : Type} [Fintype Party] [DecidableEq Party]

/-- A row as a polynomial. -/
noncomputable def toPoly {f : ℕ} (r : Fin (f + 1) → F) : F[X] := ∑ τ : Fin (f + 1), C (r τ) * X ^ (τ : ℕ)

theorem eval_toPoly {f : ℕ} (r : Fin (f + 1) → F) (y : F) : (toPoly r).eval y = evalRow r y := by
  simp [toPoly, evalRow, eval_finsetSum]

theorem coeff_toPoly {f : ℕ} (r : Fin (f + 1) → F) (τ : Fin (f + 1)) : (toPoly r).coeff τ = r τ := by
  simp only [toPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single τ]
  · simp
  · intro b _ hb
    have : (τ : ℕ) ≠ b := fun h => hb (Fin.ext h.symm)
    simp [this]
  · simp

theorem natDegree_toPoly {f : ℕ} (r : Fin (f + 1) → F) : (toPoly r).natDegree ≤ f := by
  unfold toPoly
  refine natDegree_sum_le_of_forall_le _ _ fun τ _ => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Nat.lt_succ_iff.mp τ.isLt

theorem toPoly_injective {f : ℕ} : Function.Injective (toPoly (F := F) (f := f)) := by
  intro r r' h
  funext τ
  rw [← coeff_toPoly r τ, ← coeff_toPoly r' τ, h]

theorem degree_lt_of_natDegree_le {p : F[X]} {n m : ℕ} (h : p.natDegree ≤ n) (hm : n < m) : p.degree < m := by
  refine (degree_le_of_natDegree_le h).trans_lt ?_
  exact_mod_cast hm

/-- Two rows that agree at `f + 1` distinct points are equal. -/
theorem row_ext_of_agree {f : ℕ} (r r' : Fin (f + 1) → F) (s : Finset F) (hs : f + 1 ≤ s.card)
    (h : ∀ y ∈ s, evalRow r y = evalRow r' y) : r = r' := by
  apply toPoly_injective
  refine eq_of_degree_sub_lt_of_eval_finset_eq s ?_ fun y hy => by rw [eval_toPoly, eval_toPoly]; exact h y hy
  refine degree_lt_of_natDegree_le ((natDegree_sub_le _ _).trans (max_le (natDegree_toPoly r) (natDegree_toPoly r'))) ?_
  omega

theorem evalRow_add {f : ℕ} (r r' : Fin (f + 1) → F) (y : F) : evalRow (r + r') y = evalRow r y + evalRow r' y := by
  simp [evalRow, add_mul, Finset.sum_add_distrib]

theorem evalRow_sub {f : ℕ} (r r' : Fin (f + 1) → F) (y : F) : evalRow (r - r') y = evalRow r y - evalRow r' y := by
  simp [evalRow, sub_mul, Finset.sum_sub_distrib]

theorem evalRow_zero {f : ℕ} (y : F) : evalRow (0 : Fin (f + 1) → F) y = 0 := by simp [evalRow]

theorem evalRow_smul {f : ℕ} (c : F) (r : Fin (f + 1) → F) (y : F) : evalRow (c • r) y = c * evalRow r y := by
  simp [evalRow, Finset.mul_sum, mul_assoc]

/-- The field has more elements than there are parties. -/
theorem card_party_lt (x : Party → F) (inj : Function.Injective x) (ne : ∀ i, x i ≠ 0) :
    Fintype.card Party < Fintype.card F := by
  classical
  have h1 : (univ.image x).card = Fintype.card Party := by
    rw [card_image_of_injective _ inj]; rfl
  have h2 : (0 : F) ∉ univ.image x := by simp [ne]
  have h3 : (insert (0 : F) (univ.image x)).card ≤ Fintype.card F := card_le_univ _
  rw [card_insert_of_notMem h2, h1] at h3
  omega

/-! ## Lagrange bases -/
/-- The Lagrange basis polynomial of a base party. -/
noncomputable def Lag (x : Party → F) (base : Finset Party) (b : Party) : F[X] :=
  ∏ d ∈ base.erase b, (C (x b - x d)⁻¹ * (X - C (x d)))

theorem eval_Lag (x : Party → F) (base : Finset Party) (b : Party) (a : F) :
    (Lag x base b).eval a = lag x base b a := by
  simp [Lag, lag, eval_prod, div_eq_mul_inv, mul_comm]

theorem natDegree_Lag (x : Party → F) (base : Finset Party) (b : Party) (hb : b ∈ base) :
    (Lag x base b).natDegree ≤ base.card - 1 := by
  unfold Lag
  refine (natDegree_prod_le _ _).trans ?_
  have h1 : ∀ d ∈ base.erase b, (C (x b - x d)⁻¹ * (X - C (x d))).natDegree ≤ 1 := fun d _ =>
    (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_sub_C])
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, smul_eq_mul, mul_one, card_erase_of_mem hb]

theorem lag_self (x : Party → F) (inj : Function.Injective x) (base : Finset Party) (b : Party) :
    lag x base b (x b) = 1 := by
  unfold lag
  refine Finset.prod_eq_one fun d hd => ?_
  have hdb : d ≠ b := (Finset.mem_erase.1 hd).1
  have : x b - x d ≠ 0 := sub_ne_zero.2 fun h => hdb (inj h).symm
  exact div_self this

theorem lag_other (x : Party → F) (base : Finset Party) (b b' : Party) (hb : b ∈ base) (hne : b ≠ b') :
    lag x base b' (x b) = 0 := by
  unfold lag
  refine Finset.prod_eq_zero (i := b) (Finset.mem_erase.2 ⟨hne, hb⟩) ?_
  simp

/-- Lagrange interpolation over the base reproduces a polynomial of degree below the size of the base. -/
theorem lag_reproduces (x : Party → F) (inj : Function.Injective x) (base : Finset Party) (P : F[X])
    (hP : P.natDegree < base.card) (a : F) :
    ∑ b ∈ base, lag x base b a * P.eval (x b) = P.eval a := by
  have key : (∑ b ∈ base, C (P.eval (x b)) * Lag x base b) = P := by
    refine eq_of_degree_sub_lt_of_eval_finset_eq (base.image x) ?_ fun y hy => ?_
    · rw [card_image_of_injective _ inj]
      refine degree_lt_of_natDegree_le (n := base.card - 1) ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_
      · refine natDegree_sum_le_of_forall_le _ _ fun b hb => (natDegree_C_mul_le _ _).trans (natDegree_Lag x base b hb)
      · omega
      · omega
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      simp only [eval_finsetSum, eval_mul, eval_C, eval_Lag]
      rw [Finset.sum_eq_single b]
      · rw [lag_self x inj]; ring
      · intro b' _ hb'; rw [lag_other x base b b' hb (Ne.symm hb')]; ring
      · intro h; exact absurd hb h
  conv_rhs => rw [← key]
  simp [eval_finsetSum, eval_Lag, mul_comm]

/-! ## The vanishing polynomial -/
/-- The vanishing polynomial of the corrupt points. -/
noncomputable def Zp (x : Party → F) (C' : Finset Party) : F[X] := ∏ c ∈ C', (X - C (x c))

theorem eval_Zp (x : Party → F) (C' : Finset Party) (a : F) : (Zp x C').eval a = Z x C' a := by
  simp [Zp, Z, eval_prod]

theorem Zp_monic (x : Party → F) (C' : Finset Party) : (Zp x C').Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem natDegree_Zp (x : Party → F) (C' : Finset Party) : (Zp x C').natDegree = C'.card := by
  unfold Zp
  rw [natDegree_prod_of_monic _ _ fun c _ => monic_X_sub_C _]
  simp

theorem Zp_ne_zero (x : Party → F) (C' : Finset Party) : Zp x C' ≠ 0 := (Zp_monic x C').ne_zero

/-- A polynomial that vanishes at the corrupt points is a multiple of `Z`. -/
theorem Zp_dvd (x : Party → F) (inj : Function.Injective x) (C' : Finset Party) (P : F[X])
    (h : ∀ c ∈ C', P.eval (x c) = 0) : Zp x C' ∣ P := by
  unfold Zp
  refine Finset.prod_dvd_of_coprime ?_ fun c hc => dvd_iff_isRoot.2 (h c hc)
  intro c₁ _ d _ hcd
  exact (pairwise_coprime_X_sub_C inj) hcd

end Freshet.Locks
