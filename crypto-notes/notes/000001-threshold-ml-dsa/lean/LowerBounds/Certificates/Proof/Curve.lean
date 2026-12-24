import Common.Tools.Mean
import LowerBounds.Certificates.Statement.Shares
/-! # Polynomials with vector coefficients -/
noncomputable section
namespace LowerBounds.Certificates
open Classical Common Finset Function Polynomial
open scoped ENNReal

variable {F V ι : Type} [Field F] [AddCommGroup V] [Module F V] {d : ℕ}

theorem chance_eq {α : Type} (p : PMF α) (E : α → Prop) : chance p E = (mean p fun a => ind (E a)).toReal := by
  rw [mean_ind]; rfl

theorem Curve.val_add (p g : Curve V d) (a : F) : (p + g).val a = p.val a + g.val a := by
  simp [Curve.val, sum_add_distrib]

theorem Curve.val_sub (p g : Curve V d) (a : F) : (p - g).val a = p.val a - g.val a := by
  simp [Curve.val, sum_sub_distrib, smul_sub]

theorem Curve.val_zero (p : Curve V d) : p.val (0 : F) = p 0 := by
  simp [Curve.val, Fin.sum_univ_succ]

/-- A polynomial of degree at most `d` that vanishes at `d + 1` points is zero. -/
theorem Curve.eq_zero (p : Curve V d) (s : Finset F) (hs : d + 1 ≤ s.card) (h : ∀ a ∈ s, p.val a = 0) : p = 0 := by
  funext k
  refine (Module.forall_dual_apply_eq_zero_iff F (p k)).1 fun φ => ?_
  let g : F[X] := ∑ k : Fin (d + 1), C (φ (p k)) * X ^ (k : ℕ)
  have hdeg : g.degree < s.card :=
    lt_of_lt_of_le (degree_sum_fin_lt fun k : Fin (d + 1) => φ (p k)) (by exact_mod_cast hs)
  have hg : g = 0 := eq_zero_of_degree_lt_of_eval_finset_eq_zero s hdeg fun a ha => by
    have := congrArg φ (h a ha)
    rw [Curve.val, map_sum, map_zero] at this
    rw [← this, eval_finsetSum]
    refine sum_congr rfl fun k _ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, map_smul, smul_eq_mul, mul_comm]
  have := congrArg (fun u : F[X] => u.coeff k) hg
  simp only [g, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
  rw [Finset.sum_eq_single k (fun b _ hb => if_neg fun e => hb (Fin.ext e.symm)) (by simp)] at this
  simpa using this

theorem Curve.ext_points (p g : Curve V d) (s : Finset F) (hs : d + 1 ≤ s.card) (h : ∀ a ∈ s, p.val a = g.val a) :
    p = g :=
  sub_eq_zero.1 (Curve.eq_zero (p - g) s hs fun a ha => by rw [Curve.val_sub, h a ha, sub_self])

/-- The multiples of a vector by the values of a scalar polynomial. -/
def Curve.ofPoly (d : ℕ) (g : F[X]) (δ : V) : Curve V d := fun k => g.coeff k • δ

theorem Curve.val_ofPoly (g : F[X]) (hg : g.natDegree ≤ d) (δ : V) (a : F) :
    (Curve.ofPoly d g δ).val a = g.eval a • δ := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hg), ← Fin.sum_univ_eq_sum_range (fun k => g.coeff k * a ^ k), sum_smul]
  simp [Curve.val, Curve.ofPoly, smul_smul, mul_comm]

/-- A polynomial with values on the line of `δ` that vanishes exactly on a set of at most `d` points. -/
theorem exists_vanishing (Z : Finset F) (hZ : Z.card ≤ d) :
    ∃ g : F[X], g.natDegree ≤ d ∧ ∀ a, g.eval a = 0 ↔ a ∈ Z := by
  refine ⟨∏ z ∈ Z, (X - C z), ?_, fun a => ?_⟩
  · rw [natDegree_prod_of_monic _ _ fun z _ => monic_X_sub_C z]; simpa using hZ
  · simp [eval_prod, prod_eq_zero_iff, sub_eq_zero]

/-- If two worlds give one distribution of verdicts, and each name frames in one of them, the chance of a name is at most
the sum of the chances to frame. -/
theorem two_worlds {α : Type} (p : PMF α) {E E₁ E₂ : α → Prop} (h : ∀ a, E a → E₁ a ∨ E₂ a) {ε : ℝ}
    (h₁ : chance p E₁ ≤ ε) (h₂ : chance p E₂ ≤ ε) : chance p E ≤ 2 * ε := by
  rw [chance_eq] at *
  have := toReal_le_add (mean_ind_ne_top p E₁) (mean_ind_ne_top p E₂)
    ((mean_ind_mono p fun a _ => h a).trans (mean_ind_or_le p E₁ E₂))
  linarith

end LowerBounds.Certificates
