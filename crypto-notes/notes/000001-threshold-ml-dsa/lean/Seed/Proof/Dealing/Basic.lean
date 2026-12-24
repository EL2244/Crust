import Seed.Statement.Dealing
/-! # Decoding and packing, and the polynomials that vanish on a set -/
noncomputable section
namespace Seed.Dealing
open Classical Finset Polynomial
variable {F : Type} [Field F]

theorem decoding [Fintype F] [DecidableEq F] : Decoding (F := F) := by
  intro f senders corrupt y P Q hl hP hQ hy hA
  set A := {j ∈ senders | Q.eval j = y j}
  have hcard : f + 1 ≤ #(A \ corrupt) := by
    have := Finset.le_card_sdiff corrupt A
    omega
  refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq (A \ corrupt) ?_ fun x hx => ?_
  · calc (Q - P).degree ≤ f := (Polynomial.degree_sub_le _ _).trans
          (max_le (Polynomial.degree_le_of_natDegree_le hQ) (Polynomial.degree_le_of_natDegree_le hP))
      _ < #(A \ corrupt) := by exact_mod_cast Nat.lt_of_succ_le hcard
  · obtain ⟨hxA, hxl⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨hxs, hxe⟩ := Finset.mem_filter.1 hxA
    rw [hxe, hy x (Finset.mem_sdiff.2 ⟨hxs, hxl⟩)]

theorem basis_eval (f : ℕ) (hd : ∀ l m : Fin (f + 1), ((l.val : F) = m.val → l = m)) (l m : Fin (f + 1)) :
    (basis f l).eval (-((m.val : F) + 1)) = if l = m then 1 else 0 := by
  rw [basis, Polynomial.eval_prod]
  split_ifs with h
  · subst h
    refine Finset.prod_eq_one fun i hi => ?_
    have hne : i ≠ l := Finset.ne_of_mem_erase hi
    have h2 : ((i.val : F) + 1) - ((l.val : F) + 1) ≠ 0 := fun e => hne (hd i l (by linear_combination e))
    rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C]
    field_simp
    ring
  · refine Finset.prod_eq_zero (i := m) (Finset.mem_erase.2 ⟨Ne.symm h, Finset.mem_univ _⟩) ?_
    rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    ring

theorem packing [Fintype F] [DecidableEq F] : Packing (F := F) := by
  intro f G r
  refine ⟨?_, fun hd m => ?_⟩
  · rw [Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, mul_comm]
  · rw [Polynomial.eval_finsetSum, Finset.sum_eq_single m]
    · rw [Polynomial.eval_mul, Polynomial.eval_C, basis_eval f hd, if_pos rfl, mul_one]
    · intro l _ hl
      rw [Polynomial.eval_mul, Polynomial.eval_C, basis_eval f hd, if_neg hl, mul_zero]
    · simp

/-- The polynomial of degree #W that is 1 at 0 and 0 on W. -/
def lam (W : Finset F) : F[X] := ∏ h ∈ W, (1 - C h⁻¹ * X)

theorem lam_eval_zero (W : Finset F) : (lam W).eval 0 = 1 := by simp [lam, Polynomial.eval_prod]

theorem lam_eval_mem {W : Finset F} (h0 : (0 : F) ∉ W) {j : F} (hj : j ∈ W) : (lam W).eval j = 0 := by
  rw [lam, Polynomial.eval_prod]
  refine Finset.prod_eq_zero hj ?_
  have : j ≠ 0 := fun e => h0 (e ▸ hj)
  simp [inv_mul_cancel₀ this]

theorem lam_natDegree (W : Finset F) : (lam W).natDegree ≤ #W := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have h1 : ∀ h ∈ W, (1 - C h⁻¹ * X : F[X]).natDegree ≤ 1 := fun h _ =>
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  calc ∑ h ∈ W, (1 - C h⁻¹ * X : F[X]).natDegree ≤ ∑ _h ∈ W, 1 := Finset.sum_le_sum h1
    _ = #W := by simp

/-- The further coefficients of a polynomial: coefficient i + 1 at place i. -/
def tailCoeffs (d : ℕ) (P : F[X]) : Fin d → F := fun i => P.coeff (i.val + 1)

theorem poly_coeff {d} (c : F) (r : Fin d → F) (n : ℕ) :
    (poly c r).coeff n = if n = 0 then c else if h : n - 1 < d then r ⟨n - 1, h⟩ else 0 := by
  have hs : ∀ n, (∑ i : Fin d, C (r i) * X ^ (i.val + 1) : F[X]).coeff n =
      ∑ i : Fin d, if n = i.val + 1 then r i else 0 := fun n => by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> simp
  rw [poly, Polynomial.coeff_add, Polynomial.coeff_C, hs]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [if_neg (by omega), if_neg (by omega), zero_add]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨n - 1, h⟩]
      · rw [if_pos (by simp only; omega)]
      · intro b _ hb
        rw [if_neg]
        intro e
        exact hb (Fin.ext (by simp only; omega))
      · simp
    · refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg]
      intro e
      exact h (by have := b.isLt; omega)

theorem poly_natDegree {d} (c : F) (r : Fin d → F) : (poly c r).natDegree ≤ d := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_
  rw [poly_coeff, if_neg (by omega), dif_neg (by omega)]

/-- A polynomial of degree at most d is poly of its constant and its further coefficients. -/
theorem poly_tail {d} {P : F[X]} (hP : P.natDegree ≤ d) : poly (P.eval 0) (tailCoeffs d P) = P := by
  ext n
  rw [poly_coeff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Polynomial.coeff_zero_eq_eval_zero]
  · rw [if_neg (by omega)]
    split_ifs with h
    · simp [tailCoeffs, show n - 1 + 1 = n by omega]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

theorem poly_eval_zero {d} (c : F) (r : Fin d → F) : (poly c r).eval 0 = c := by
  simp [poly, Polynomial.eval_finsetSum]

theorem tail_poly {d} (c : F) (r : Fin d → F) : tailCoeffs d (poly c r) = r := by
  funext i
  simp [tailCoeffs, poly_coeff, i.isLt]
end Seed.Dealing
