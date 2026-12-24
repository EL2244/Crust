import Ml87.Glaze.Groups.Proof.Argument.Laws
import Ml87.Glaze.Groups.Proof.Argument.Places
-- A copy of `Ml87.Glaze.Joined.Proof.Argument.Gaps` for keys on small groups.
/-! # Values, degrees and sums of the polynomials of the identity -/
noncomputable section
namespace Glaze.Game.Joined.Argument
open Polynomial Function Classical
open Finset hiding image
variable {Γ : Setting} {κ : Kind}

/-! ## Values -/
theorem eval_maskOf (e : Score) (P : Fin κ.cols → Score[X]) (j) : (maskOf X P j).eval e = maskOf e (fun g => (P g).eval e) j := by
  simp only [maskOf, eval_finset_sum, eval_mul, eval_pow, eval_X]
theorem eval_spread (e : Score) (g : Form κ) (L : Fin 17 → Score[X]) (p : Fin κ.rows → Score[X]) :
    (spread g L p).eval e = spread g (fun c => (L c).eval e) fun r => (p r).eval e := by
  simp only [spread, eval_finset_sum, eval_smul, eval_mul, Finsupp.prod, eval_prod, eval_pow]
theorem basis_eval (c t : Fin 17) : (basis c).eval ((t.val + 1 : ℕ) : Score) = if t = c then 1 else 0 :=
  (through_eval (by norm_num) _ t).trans (Pi.single_apply ..)
theorem added_eval (s : κ.Says) (r) (c : Fin 17) : (added s r).eval ((c.val + 1 : ℕ) : Score) = offset s (r, c) :=
  (through_eval (n := 22) (by norm_num) _ (c.castLE (by norm_num))).trans (dif_pos c.2)
/-- On `Ω` the rows take the values of the witness. -/
theorem rows_eval (col : Cols κ) (s : κ.Says) (r) (c : Fin 17) :
    (poly (col (rowCol r)) + added s r).eval ((c.val + 1 : ℕ) : Score) = (held col + offset s) (r, c) := by
  rw [eval_add, added_eval]; rfl

/-! ## The columns that the verifier solves -/
theorem cols_room (κ : Kind) : κ.rows + 21 ≤ κ.cols := by cases κ <;> decide
theorem rowCol_val (r : Fin κ.rows) : (rowCol r).val = 1 + r := Nat.mod_eq_of_lt (by have := cols_room κ; omega)
theorem maskCol_val (j : Fin 5) {c : ℕ} (h : c < 4) : (maskCol j c : Fin κ.cols).val = 1 + κ.rows + 4 * j + c :=
  Nat.mod_eq_of_lt (by have := cols_room κ; omega)
section Solved
variable (s : κ.Says) (γ : Fin 5 → Mix κ) (q : Quotients) (e : Score) (v : Fin κ.cols → Score)
theorem solved_row (r) : solved Γ s γ q e v (rowCol r) = v (rowCol r) := by
  rw [solved, if_neg (by rw [rowCol_val]; omega), sum_eq_zero fun j _ => if_neg fun h => ?_, add_zero]
  have := congrArg Fin.val h
  rw [rowCol_val, maskCol_val _ (by norm_num)] at this; omega
theorem solved_mask (j) {c : ℕ} (h : c < 4) : solved Γ s γ q e v (maskCol j c) = v (maskCol j c) + if c = 0 then
    (whole (mixed Γ s (γ j)) (q j)).eval e - spread (mixed Γ s (γ j)) (fun c => (basis c).eval e) (fun r => v (rowCol r) + (added s r).eval e) - maskOf e v j else 0 := by
  have eq (j') : (maskCol j c : Fin κ.cols) = maskCol j' 0 ↔ j' = j ∧ c = 0 := by
    rw [Fin.ext_iff, Fin.ext_iff, maskCol_val _ h, maskCol_val _ (by norm_num)]; omega
  rw [solved, if_neg (by rw [maskCol_val _ h]; omega)]
  simp only [eq, ite_and, sum_ite_eq', mem_univ, if_true]
/-- The solved values meet the identity. -/
theorem maskOf_solved (j) : maskOf e (solved Γ s γ q e v) j =
    (whole (mixed Γ s (γ j)) (q j)).eval e - spread (mixed Γ s (γ j)) (fun c => (basis c).eval e) fun r => v (rowCol r) + (added s r).eval e := by
  rw [maskOf, sum_congr rfl fun c hc => by rw [solved_mask s γ q e v j (mem_range.1 hc)]]
  simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_range]
  simp [maskOf]
end Solved

/-! ## Sums over `Ω` -/
theorem overΩ_eq (p : Score[X]) : overΩ p = ∑ c : Fin 17, p.eval ((c.val + 1 : ℕ) : Score) :=
  (Fin.sum_univ_eq_sum_range (fun t => p.eval ((t + 1 : ℕ) : Score)) 17).symm
theorem overΩ_add (p q : Score[X]) : overΩ (p + q) = overΩ p + overΩ q := by simp only [overΩ, eval_add, sum_add_distrib]
theorem overΩ_sub (p q : Score[X]) : overΩ (p - q) = overΩ p - overΩ q := by simp only [overΩ, eval_sub, sum_sub_distrib]
theorem overΩ_C (a : Score) : overΩ (C a) = 17 * a := by simp [overΩ]
theorem overΩ_zero : overΩ 0 = 0 := by simp [overΩ]
theorem seventeen_ne : (17 : Score) ≠ 0 := by show (17 : ZMod 16476570255361) ≠ 0; decide
theorem overΩ_whole (g : Form κ) (q) : overΩ (whole g q) = -g.coeff 0 := by
  rw [whole, overΩ_add, overΩ_C, mul_div_cancel₀ _ seventeen_ne, add_sub_cancel]
/-- A form spread over the columns sums to its value less its constant. -/
theorem overΩ_spread {g : Form κ} (hg : g ∈ columnwise κ) {p : Fin κ.rows → Score[X]} {w : Spot κ → Score}
    (h : ∀ r (c : Fin 17), (p r).eval ((c.val + 1 : ℕ) : Score) = w (r, c)) :
    overΩ (spread g basis p) = MvPolynomial.eval w g - g.coeff 0 := by
  have zero : MvPolynomial.eval w g = ∑ m ∈ g.support.erase 0, g.coeff m * ∏ c ∈ m.support, w c ^ m c + g.coeff 0 := by
    rw [MvPolynomial.eval_eq]
    by_cases z : 0 ∈ g.support
    · rw [← sum_erase_add _ _ z]; simp
    · rw [erase_eq_of_notMem z, MvPolynomial.notMem_support_iff.1 z, add_zero]
  rw [zero, add_sub_cancel_right, overΩ_eq]
  simp only [eval_spread, basis_eval, h]
  simp only [spread]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  have ne : m.support.Nonempty := Finsupp.support_nonempty_iff.2 (mem_erase.1 hm).1
  simp only [dif_pos ne, smul_eq_mul, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  refine congrArg _ (prod_congr rfl fun c hc => ?_)
  rw [← (hg m (mem_of_mem_erase hm)).2 c hc _ ne.choose_spec]
theorem eval_mixed (s : κ.Says) (γ : Mix κ) (w : Spot κ → Score) : MvPolynomial.eval w (mixed Γ s γ) = ∑ l, γ l * MvPolynomial.eval w (laws Γ s l) := by
  simp only [mixed, map_sum, MvPolynomial.smul_eval]

/-! ## Degrees -/
theorem natDegree_maskOf {P : Fin κ.cols → Score[X]} (hP : ∀ g, (P g).natDegree ≤ 21) (j) : (maskOf X P j).natDegree ≤ 58 :=
  natDegree_sum_le_of_forall_le _ _ fun c _ => (natDegree_mul_le_of_le (hP _) (natDegree_X_pow_le _)).trans (by split_ifs <;> omega)
theorem natDegree_spread {p : Fin κ.rows → Score[X]} (hp : ∀ r, (p r).natDegree ≤ 21) {g : Form κ} (hg : g ∈ columnwise κ) : (spread g basis p).natDegree ≤ 58 := by
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => (natDegree_smul_le ..).trans ?_
  refine natDegree_mul_le_of_le (m := 16) (n := 42) (natDegree_through (by norm_num) _) ((natDegree_prod_le ..).trans ?_)
  refine (sum_le_sum fun c _ => natDegree_pow_le_of_le _ (hp c.1)).trans ?_
  have := (hg m (mem_of_mem_erase hm)).1
  rw [← sum_mul]; omega
theorem natDegree_rows (col : Cols κ) (s : κ.Says) (r) : (poly (col (rowCol r)) + added s r).natDegree ≤ 21 :=
  natDegree_add_le_of_degree_le (natDegree_poly _) (natDegree_through (by norm_num) _)
theorem natDegree_whole (g : Form κ) (q) : (whole g q).natDegree ≤ 58 :=
  natDegree_add_le_of_degree_le (natDegree_mul_le_of_le (natDegree_poly (n := 57) q) natDegree_X_le) ((natDegree_C _).trans_le (Nat.zero_le _))
theorem natDegree_gap (s : κ.Says) (col γ j q) : (gap Γ s col γ j q).natDegree ≤ 58 :=
  (natDegree_sub_le_of_le (natDegree_sub_le_of_le (natDegree_whole _ q) (natDegree_maskOf (fun _ => natDegree_poly _) j))
    (natDegree_spread (natDegree_rows col s) (mixed_columnwise Γ s γ))).trans (by norm_num)

/-- For a witness that meets all laws, the quotient of the honest prover leaves no gap. -/
theorem honest_gap (s : κ.Says) (col : Cols κ) (γ : Mix κ) (j : Fin 5) (sum : overΩ (maskOf X (fun g => poly (col g)) j) = 0) (solves : Solves Γ s (held col + offset s)) :
    gap Γ s col γ j (coeffs 58 (maskOf X (fun g => poly (col g)) j + spread (mixed Γ s γ) basis fun r => poly (col (rowCol r)) + added s r).divX) = 0 := by
  rw [gap, sub_sub, sub_eq_zero]
  set G := maskOf X (fun g => poly (col g)) j + spread (mixed Γ s γ) basis fun r => poly (col (rowCol r)) + added s r with hG
  have d : G.divX.natDegree < 58 := by
    have : G.natDegree ≤ 58 := natDegree_add_le_of_degree_le (natDegree_maskOf (fun _ => natDegree_poly _) j)
      (natDegree_spread (natDegree_rows col s) (mixed_columnwise Γ s γ))
    rw [natDegree_divX_eq_natDegree_tsub_one]; omega
  have total : overΩ G = -(mixed Γ s γ).coeff 0 := by
    rw [hG, overΩ_add, sum, overΩ_spread (mixed_columnwise Γ s γ) (rows_eval col s), eval_mixed, sum_eq_zero fun l _ => by rw [solves l, mul_zero]]
    ring
  rw [whole, poly_coeffs d, eq_sub_of_add_eq (divX_mul_X_add G), overΩ_sub, total, overΩ_C, sub_sub_cancel, mul_div_cancel_left₀ _ seventeen_ne, sub_add_cancel]

end Glaze.Game.Joined.Argument
