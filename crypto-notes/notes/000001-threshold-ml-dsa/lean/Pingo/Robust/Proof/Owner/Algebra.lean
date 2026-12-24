import Pingo.Robust.Statement.Owner
import Pingo.Robust.Proof.Owner.Uniform
import Pingo.Seeds.Witness.Sharing
import Pingo.Seeds.Proof.Forms

/-! # The owner's polynomial: coefficients and completeness -/
noncomputable section
namespace Pingo.Robust.Proof.Owner
open Finset Function Classical Common Seeds Robust.Owner
open scoped Polynomial ENNReal
variable {F : Type} {n d : ℕ} [Field F] (π : Places n F)

/-- The polynomial with the value `v` at 0 and the coefficients `a` of degree 1 to `d`. -/
def whole (v : F) (a : Fin d → F) : F[X] := Polynomial.C v + ∑ k, Polynomial.C (a k) * Polynomial.X ^ (k.val + 1)

lemma whole_at (v : F) (a : Fin d → F) (j : Fin n) : (whole v a).eval (π.x j) = v + zeroed π a j := by
  simp [whole, zeroed, Polynomial.eval_finsetSum]

lemma whole_zero (v : F) (a : Fin d → F) : (whole v a).eval 0 = v := by simp [whole, Polynomial.eval_finsetSum]

lemma degree_whole (v : F) (a : Fin d → F) : (whole v a).degree ≤ d := by
  refine (Polynomial.degree_add_le _ _).trans (max_le (Polynomial.degree_C_le.trans (by exact_mod_cast Nat.zero_le d)) ?_)
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun k _ => (Polynomial.degree_C_mul_X_pow_le _ _).trans ?_)
  exact_mod_cast k.2

lemma upper_whole (v : F) (a : Fin d → F) : upper d (whole v a) = a := by
  funext k
  rw [upper, whole, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, Polynomial.finsetSum_coeff, sum_eq_single k]
  · simp
  · intro l _ hl
    rw [Polynomial.coeff_C_mul_X_pow, if_neg fun c => hl (Fin.ext (by omega))]
  · simp

lemma whole_upper {g : F[X]} (h : g.degree ≤ d) : whole (g.eval 0) (upper d g) = g := by
  conv_rhs => rw [g.as_sum_range' (d + 1) (Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le h)), sum_range_succ', sum_range]
  simp only [whole, upper, Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.monomial_zero_left]
  exact add_comm _ _

lemma zeroed_upper {g : F[X]} (h : g.degree ≤ d) (j : Fin n) : zeroed π (upper d g) j = g.eval (π.x j) - g.eval 0 := by
  conv_rhs => rw [← whole_upper h, whole_at, whole_zero, add_sub_cancel_left]

lemma zeroed_add (a a' : Fin d → F) (j : Fin n) : zeroed π (a + a') j = zeroed π a j + zeroed π a' j := by
  simp only [zeroed, Pi.add_apply, add_mul, sum_add_distrib]

lemma zeroed_smul (c : F) (a : Fin d → F) (j : Fin n) : zeroed π (c • a) j = c * zeroed π a j := by
  simp only [zeroed, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

lemma upper_add (g g' : F[X]) : upper d (g + g') = upper d g + upper d g' := funext fun _ => Polynomial.coeff_add ..

lemma upper_mul (c : F) (g : F[X]) : upper d (Polynomial.C c * g) = c • upper d g := funext fun _ => Polynomial.coeff_C_mul ..

lemma upper_sub_C (g : F[X]) (c : F) : upper d (g - Polynomial.C c) = upper d g := funext fun _ => by
  simp [upper, Polynomial.coeff_C_succ]

lemma passes_cons (v : F) (a : Fin d → F) (j : Fin n) (y : F) : Seeds.Passes π (Fin.cons v a) j y ↔ v + zeroed π a j = y := by
  simp [Seeds.Passes, zeroed, Fin.sum_univ_succ]

lemma degree_mul_add {Δ Γ : F[X]} (χ : F) (h : Δ.degree ≤ d) (h' : Γ.degree ≤ d) : (Polynomial.C χ * Δ + Γ).degree ≤ d :=
  (Polynomial.degree_add_le _ _).trans (max_le (by rw [← Polynomial.smul_eq_C_mul]; exact (Polynomial.degree_smul_le _ _).trans h) h')

theorem complete : Complete := by
  intro n d F _ π Δ Γ χ h h' z j
  simp [zeroed_upper π (degree_mul_add χ h h'), z]

/-- Coefficients that pass at `d + 1` points of a polynomial of degree `d` make it zero at 0. -/
lemma zero_of_passes {g : F[X]} (h : g.degree ≤ d) {a : Fin d → F} {S : Finset (Fin n)} (hS : d + 1 ≤ #S)
    (e : ∀ j ∈ S, zeroed π a j = g.eval (π.x j)) : g.eval 0 = 0 :=
  Seeds.Proof.determined n F π S d _ _ _ hS ⟨g, h, rfl, fun _ _ => rfl⟩
    ⟨whole 0 a, degree_whole 0 a, whole_zero 0 a, fun j hj => by rw [whole_at, zero_add, e j hj]⟩

/-- At `d` places or fewer any points pass on some coefficients. -/
lemma exists_zeroed {S : Finset (Fin n)} (h : #S ≤ d) (y : Fin n → F) : ∃ a : Fin d → F, ∀ j ∈ S, zeroed π a j = y j := by
  obtain ⟨g, a, b, c⟩ := Seeds.Witness.shares_void π S d h y 0
  exact ⟨upper d g, fun j hj => by rw [zeroed_upper π a, b, c j hj, sub_zero]⟩

lemma root_le {ν : PMF F} {γ : ℝ≥0∞} (h : ∀ x, ν x ≤ γ) {c : F} (hc : c ≠ 0) (b : F) :
    mean ν (fun a => ind (a * c + b = 0)) ≤ γ :=
  (mean_ind_mono _ fun a _ e => by field_simp; linear_combination e).trans ((mean_ind_eq ν (-b / c)).le.trans (h _))

end Pingo.Robust.Proof.Owner
