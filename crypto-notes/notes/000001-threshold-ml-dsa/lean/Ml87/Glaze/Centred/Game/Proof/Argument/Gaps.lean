import Ml87.Glaze.Centred.Game.Proof.Argument.Laws
import Ml87.Glaze.Centred.Game.Proof.Argument.Places
-- A copy of `Glaze.Centred.Game.Proof.Argument.Gaps` at the constants of ML-DSA-87.
/-! # Values, degrees and sums of the polynomials of the two identities -/
noncomputable section
namespace Glaze.Game.Argument
open Polynomial Function Classical
open Finset hiding image
variable {Γ : Setting}

/-! ## Values -/
section Values
variable (e : Score) (P : Fin 224 → Score[X]) (j : Fin 5) (p : Fin 146 → Score[X])
theorem eval_maskOne : (maskOne X P j).eval e = maskOne e (fun g => (P g).eval e) j := by
  simp only [maskOne, eval_finset_sum, eval_mul, eval_pow, eval_X]
theorem eval_maskTwo : (maskTwo X P j).eval e = maskTwo e (fun g => (P g).eval e) j := by
  simp only [maskTwo, eval_finset_sum, eval_mul, eval_pow, eval_X]
theorem eval_rule (r) : (rule r p).eval e = rule r fun r' => (p r').eval e := by
  unfold rule; split_ifs <;> simp only [eval_mul, eval_sub, eval_pow, eval_one, eval_ofNat, eval_zero]
theorem eval_rules (γ : Mix) : (γ.rules p).eval e = γ.rules fun r => (p r).eval e := by
  simp only [Mix.rules, eval_finset_sum, eval_smul, eval_rule]
theorem eval_spread (g : Form) (L : Fin 16 → Score[X]) :
    (spread g L p).eval e = spread g (fun c => (L c).eval e) fun r => (p r).eval e := by
  simp only [spread, eval_finset_sum, eval_smul, eval_mul, Finsupp.prod, eval_prod, eval_pow]
end Values
/-- The masking polynomials read the first 221 columns alone. -/
theorem maskOne_congr {S : Type} [CommRing S] (e : S) {v v' : Fin 224 → S} (h : ∀ g, g.val < 221 → v g = v' g) (j) :
    maskOne e v j = maskOne e v' j := sum_congr rfl fun c hc => by
  rw [h _ ((Nat.mod_le ..).trans_lt (by have := mem_range.1 hc; omega))]
theorem maskTwo_congr {S : Type} [CommRing S] (e : S) {v v' : Fin 224 → S} (h : ∀ g, g.val < 221 → v g = v' g) (j) :
    maskTwo e v j = maskTwo e v' j := sum_congr rfl fun c hc => by
  rw [h _ ((Nat.mod_le ..).trans_lt (by have := mem_range.1 hc; omega))]
theorem vanish_eval (c : Fin 16) : vanish.eval ((c.val + 1 : ℕ) : Score) = 0 := by
  rw [vanish, eval_prod]; exact prod_eq_zero (mem_range.2 c.2) (by simp only [eval_sub, eval_X, eval_C, sub_self])
theorem basis_eval (c t : Fin 16) : (basis c).eval ((t.val + 1 : ℕ) : Score) = if t = c then 1 else 0 :=
  (through_eval (by norm_num) _ t).trans (Pi.single_apply ..)
theorem added_eval (x y r) (c : Fin 16) : (added x y r).eval ((c.val + 1 : ℕ) : Score) = offset x y (r, c) :=
  (through_eval (n := 22) (by norm_num) _ (c.castLE (by norm_num))).trans (dif_pos c.2)
/-- On `Ω` the rows take the values of the witness. -/
theorem rows_eval (col : Fin 224 → Fin 22 → Score) (x y) (r : Fin 146) (c : Fin 16) :
    (poly (col (r.castLE (by norm_num))) + added x y r).eval ((c.val + 1 : ℕ) : Score) = held col (r, c) + offset x y (r, c) := by
  rw [eval_add, added_eval]; rfl

/-! ## Sums over `Ω` -/
theorem overΩ_eq (p : Score[X]) : overΩ p = ∑ c : Fin 16, p.eval ((c.val + 1 : ℕ) : Score) :=
  (Fin.sum_univ_eq_sum_range (fun t => p.eval ((t + 1 : ℕ) : Score)) 16).symm
theorem overΩ_add (p q : Score[X]) : overΩ (p + q) = overΩ p + overΩ q := by simp only [overΩ, eval_add, sum_add_distrib]
theorem overΩ_sub (p q : Score[X]) : overΩ (p - q) = overΩ p - overΩ q := by simp only [overΩ, eval_sub, sum_sub_distrib]
theorem overΩ_C (a : Score) : overΩ (C a) = 16 * a := by simp [overΩ]
theorem overΩ_zero : overΩ 0 = 0 := by simp [overΩ]
theorem sixteen_ne : (16 : Score) ≠ 0 := by show (16 : ZMod 16476570255361) ≠ 0; decide
/-- A form spread over the columns sums to its value less its constant. -/
theorem overΩ_spread {g : Form} (hg : g ∈ columnwise) {p : Fin 146 → Score[X]} {w : Spot → Score}
    (h : ∀ r (c : Fin 16), (p r).eval ((c.val + 1 : ℕ) : Score) = w (r, c)) :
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

/-! ## Degrees -/
theorem natDegree_poly {n : ℕ} (a : Fin (n + 1) → Score) : (poly a).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun r _ => (natDegree_monomial_le _).trans (Nat.le_of_lt_succ r.2)
theorem natDegree_through {n : ℕ} (h : n + 1 < 2 ^ 20) (a : Fin (n + 1) → Score) : (through a).natDegree ≤ n :=
  natDegree_le_of_degree_le (through_degree h a)
theorem poly_coeffs {n : ℕ} {p : Score[X]} (h : p.natDegree < n) : poly (coeffs n p) = p :=
  (Fin.sum_univ_eq_sum_range (fun r => monomial r (p.coeff r)) n).trans (as_sum_range' p n h).symm
theorem vanish_monic : vanish.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
theorem natDegree_vanish : vanish.natDegree = 16 := by
  rw [vanish, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul]
section Degrees
variable {P : Fin 224 → Score[X]} (hP : ∀ g, (P g).natDegree ≤ 21) (j : Fin 5) {p : Fin 146 → Score[X]} (hp : ∀ r, (p r).natDegree ≤ 21)
include hP in
theorem natDegree_maskOne : (maskOne X P j).natDegree ≤ 173 := natDegree_sum_le_of_forall_le _ _ fun c _ =>
  (natDegree_mul_le_of_le (hP _) (natDegree_X_pow_le _)).trans (by split_ifs <;> omega)
include hP in
theorem natDegree_maskTwo : (maskTwo X P j).natDegree ≤ 57 := natDegree_sum_le_of_forall_le _ _ fun c _ =>
  (natDegree_mul_le_of_le (hP _) (natDegree_X_pow_le _)).trans (by split_ifs <;> omega)
include hp in
theorem natDegree_rule (r) : (rule r p).natDegree ≤ 189 := by
  have one : (1 : Score[X]).natDegree ≤ 21 := by simp
  have sq (a : Score[X]) (ha : a.natDegree = 0) : (p r ^ 2 - a).natDegree ≤ 42 :=
    (natDegree_sub_le_of_le (natDegree_pow_le_of_le 2 (hp r)) ha.le).trans (by norm_num)
  unfold rule
  split_ifs
  · exact natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le (hp r) (sq 1 natDegree_one))
      (sq 4 (natDegree_ofNat _))) (sq 9 (natDegree_ofNat _))) (sq 16 (natDegree_ofNat _))
  · exact (natDegree_mul_le_of_le (hp r) (natDegree_sub_le_of_le (hp r) one)).trans (by norm_num)
  · exact (natDegree_mul_le_of_le (hp r) (natDegree_sub_le_of_le one (hp _))).trans (by norm_num)
  · simp
include hp in
theorem natDegree_rules (γ : Mix) : (γ.rules p).natDegree ≤ 189 :=
  natDegree_sum_le_of_forall_le _ _ fun r _ => (natDegree_smul_le ..).trans (natDegree_rule hp r)
include hp in
theorem natDegree_spread {g : Form} (hg : g ∈ columnwise) : (spread g basis p).natDegree ≤ 57 := by
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => (natDegree_smul_le ..).trans ?_
  refine natDegree_mul_le_of_le (m := 15) (n := 42) (natDegree_through (by norm_num) _) ((natDegree_prod_le ..).trans ?_)
  refine (sum_le_sum fun c _ => natDegree_pow_le_of_le _ (hp c.1)).trans ?_
  have := (hg m (mem_of_mem_erase hm)).1
  rw [← sum_mul]; omega
end Degrees
theorem natDegree_rows (col : Fin 224 → Fin 22 → Score) (x y) (r : Fin 146) :
    (poly (col (r.castLE (by norm_num))) + added x y r).natDegree ≤ 21 :=
  natDegree_add_le_of_degree_le (natDegree_poly _) (natDegree_through (by norm_num) _)
theorem natDegree_gaps (t : Start Γ) (col γ j q₁ q₂) :
    (gaps t col γ j q₁ q₂).1.natDegree ≤ 189 ∧ (gaps t col γ j q₁ q₂).2.natDegree ≤ 57 := by
  have hP (g) : (poly (col g)).natDegree ≤ 21 := natDegree_poly _
  have hp := natDegree_rows col t.2.2.2.1 t.2.2.2.2.2.2
  have a : (poly q₁).natDegree ≤ 173 := natDegree_poly q₁
  have b : (poly q₂).natDegree ≤ 56 := natDegree_poly q₂
  simp only [gaps]
  refine ⟨(natDegree_sub_le_of_le (m := 189) (n := 189) ?_ ?_).trans (by norm_num), ?_⟩
  · exact natDegree_mul_le_of_le (n := 173) natDegree_vanish.le ((natDegree_sub_le_of_le a (natDegree_maskOne hP j)).trans (by norm_num))
  · exact natDegree_rules hp γ
  · exact (natDegree_sub_le_of_le (natDegree_sub_le_of_le (natDegree_add_le_of_degree_le
      (natDegree_mul_le_of_le b natDegree_X_le) ((natDegree_C _).trans_le (Nat.zero_le _)))
      (natDegree_maskTwo hP j)) (natDegree_spread hp (laws_columnwise γ _ t.2.1))).trans (by norm_num)

/-! ## The honest quotients -/
/-- A polynomial that vanishes on `Ω` is a multiple of `vanish`. -/
theorem vanish_dvd {p : Score[X]} (h : ∀ c : Fin 16, p.eval ((c.val + 1 : ℕ) : Score) = 0) : vanish ∣ p := by
  rw [vanish, ← Fin.prod_univ_eq_prod_range (fun t => X - C ((t + 1 : ℕ) : Score)) 16]
  exact prod_dvd_of_coprime (fun a _ b _ ne => pairwise_coprime_X_sub_C (node_inj 16 (by norm_num)) ne) fun c _ => dvd_iff_isRoot.2 (h c)
theorem eval_laws (γ : Mix) (ρ : Row) (s : Shown) (w : Spot → Score) :
    MvPolynomial.eval w (γ.laws ρ s) = ∑ l, γ (.inr l) * MvPolynomial.eval w (l.form ρ s) := by
  simp only [Mix.laws, map_sum, MvPolynomial.smul_eval]
/-- For a witness that meets all constraints, the quotients of the honest prover leave no gap. -/
theorem honest_gaps (t : Start Γ) (col : Fin 224 → Fin 22 → Score) (γ : Mix) (j : Fin 5)
    (sum : overΩ (maskTwo X (fun g => poly (col g)) j) = 0)
    (solves : Solves (Γ.row (Shown.size t.2.1)) t.2.1 fun c => held col c + offset t.2.2.2.1 t.2.2.2.2.2.2 c) :
    let P (g) := poly (col g); let rows (r : Fin 146) := P (r.castLE (by norm_num)) + added t.2.2.2.1 t.2.2.2.2.2.2 r
    gaps t col γ j (coeffs 174 (maskOne X P j + γ.rules rows /ₘ vanish))
      (coeffs 57 (maskTwo X P j + spread (γ.laws (Γ.row (Shown.size t.2.1)) t.2.1) basis rows).divX) = 0 := by
  intro P rows
  have hP (g) : (P g).natDegree ≤ 21 := natDegree_poly _
  have hp (r) : (rows r).natDegree ≤ 21 := natDegree_rows ..
  have vals (r) (c : Fin 16) : (rows r).eval ((c.val + 1 : ℕ) : Score) = _ := rows_eval col _ _ r c
  refine Prod.mk_eq_zero.2 ⟨?_, ?_⟩
  · have dvd : vanish ∣ γ.rules rows := vanish_dvd fun c => by
      simp only [eval_rules, vals]
      exact sum_eq_zero fun r _ => by rw [solves.1 r c, smul_zero]
    have d : (maskOne X P j + γ.rules rows /ₘ vanish).natDegree < 174 :=
      Nat.lt_succ_of_le (natDegree_add_le_of_degree_le (natDegree_maskOne hP j) (by
        have := natDegree_rules hp γ
        rw [natDegree_divByMonic _ vanish_monic, natDegree_vanish]; omega))
    rw [poly_coeffs d, add_sub_cancel_left, sub_eq_zero]
    have := modByMonic_add_div (γ.rules rows) vanish
    rw [(modByMonic_eq_zero_iff_dvd vanish_monic).2 dvd, zero_add] at this
    rw [this]
  · set G := maskTwo X P j + spread (γ.laws (Γ.row (Shown.size t.2.1)) t.2.1) basis rows with hG
    have d : G.divX.natDegree < 57 := by
      have : G.natDegree ≤ 57 := natDegree_add_le_of_degree_le (natDegree_maskTwo hP j) (natDegree_spread hp (laws_columnwise _ _ _))
      rw [natDegree_divX_eq_natDegree_tsub_one]; omega
    have s : overΩ G = -(γ.laws (Γ.row (Shown.size t.2.1)) t.2.1).coeff 0 := by
      rw [hG, overΩ_add, sum, overΩ_spread (w := fun c => held col c + offset t.2.2.2.1 t.2.2.2.2.2.2 c) (laws_columnwise _ _ _) vals, eval_laws, sum_eq_zero fun l _ => by rw [solves.2 l, mul_zero]]
      ring
    show poly _ * X + C ((_ - overΩ (poly _ * X)) / 16) - maskTwo X P j - spread _ basis rows = 0
    rw [poly_coeffs d, eq_sub_of_add_eq (divX_mul_X_add G), overΩ_sub, s, overΩ_C, sub_sub_cancel, mul_div_cancel_left₀ _ sixteen_ne,
      sub_add_cancel, sub_sub, sub_self]

end Glaze.Game.Argument
