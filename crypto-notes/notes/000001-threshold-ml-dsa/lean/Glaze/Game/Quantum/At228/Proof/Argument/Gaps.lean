import Glaze.Game.Proof.Argument.Laws
import Glaze.Game.Quantum.At228.Statement.Argument
import Glaze.Game.Quantum.At228.Proof.Argument.Places
import Glaze.Game.Proof.Argument.Gaps
/-! # Values, degrees and sums of the polynomials of the two identities -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (columnwise eval_laws eval_rules laws_columnwise natDegree_poly natDegree_through natDegree_vanish overΩ_C overΩ_add overΩ_spread overΩ_sub poly_coeffs sixteen_ne through_eval vanish_dvd vanish_monic)
end Glaze.Game.At228.Argument
noncomputable section
namespace Glaze.Game.At228.Argument
open Polynomial Function Classical
open Finset hiding image
variable {Γ : Setting}

/-! ## Values -/
section Values
variable (e : Score) (P : Fin 236 → Score[X]) (j : Fin 6) (p : Fin 146 → Score[X])
theorem eval_maskOne : (maskOne X P j).eval e = maskOne e (fun g => (P g).eval e) j := by
  simp only [maskOne, eval_finset_sum, eval_mul, eval_pow, eval_X]
theorem eval_maskTwo : (maskTwo X P j).eval e = maskTwo e (fun g => (P g).eval e) j := by
  simp only [maskTwo, eval_finset_sum, eval_mul, eval_pow, eval_X]
end Values
/-- The masking polynomials read the first 236 columns alone. -/
theorem maskOne_congr {S : Type} [CommRing S] (e : S) {v v' : Fin 236 → S} (h : ∀ g, g.val < 236 → v g = v' g) (j) :
    maskOne e v j = maskOne e v' j := sum_congr rfl fun c hc => by
  rw [h _ ((Nat.mod_le ..).trans_lt (by have := mem_range.1 hc; omega))]
theorem maskTwo_congr {S : Type} [CommRing S] (e : S) {v v' : Fin 236 → S} (h : ∀ g, g.val < 236 → v g = v' g) (j) :
    maskTwo e v j = maskTwo e v' j := sum_congr rfl fun c hc => by
  rw [h _ ((Nat.mod_le ..).trans_lt (by have := mem_range.1 hc; omega))]
theorem added_eval (x y r) (c : Fin 16) : (added x y r).eval ((c.val + 1 : ℕ) : Score) = offset x y (r, c) :=
  (through_eval (n := 23) (by norm_num) _ (c.castLE (by norm_num))).trans (dif_pos c.2)
/-- On `Ω` the rows take the values of the witness. -/
theorem rows_eval (col : Fin 236 → Fin 23 → Score) (x y) (r : Fin 146) (c : Fin 16) :
    (poly (col (r.castLE (by norm_num))) + added x y r).eval ((c.val + 1 : ℕ) : Score) = held col (r, c) + offset x y (r, c) := by
  rw [eval_add, added_eval]; rfl

/-! ## Degrees -/
section Degrees
variable {P : Fin 236 → Score[X]} (hP : ∀ g, (P g).natDegree ≤ 22) (j : Fin 6) {p : Fin 146 → Score[X]} (hp : ∀ r, (p r).natDegree ≤ 22)
include hP in
theorem natDegree_maskOne : (maskOne X P j).natDegree ≤ 182 := natDegree_sum_le_of_forall_le _ _ fun c _ =>
  (natDegree_mul_le_of_le (hP _) (natDegree_X_pow_le _)).trans (by split_ifs <;> omega)
include hP in
theorem natDegree_maskTwo : (maskTwo X P j).natDegree ≤ 59 := natDegree_sum_le_of_forall_le _ _ fun c _ =>
  (natDegree_mul_le_of_le (hP _) (natDegree_X_pow_le _)).trans (by split_ifs <;> omega)
include hp in
theorem natDegree_rule (r) : (rule r p).natDegree ≤ 198 := by
  have one : (1 : Score[X]).natDegree ≤ 22 := by simp
  have sq (a : Score[X]) (ha : a.natDegree = 0) : (p r ^ 2 - a).natDegree ≤ 44 :=
    (natDegree_sub_le_of_le (natDegree_pow_le_of_le 2 (hp r)) ha.le).trans (by norm_num)
  unfold rule
  split_ifs
  · exact natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le (hp r) (sq 1 natDegree_one))
      (sq 4 (natDegree_ofNat _))) (sq 9 (natDegree_ofNat _))) (sq 16 (natDegree_ofNat _))
  · exact (natDegree_mul_le_of_le (hp r) (natDegree_sub_le_of_le (hp r) one)).trans (by norm_num)
  · exact (natDegree_mul_le_of_le (hp r) (natDegree_sub_le_of_le one (hp _))).trans (by norm_num)
  · simp
include hp in
theorem natDegree_rules (γ : Mix) : (γ.rules p).natDegree ≤ 198 :=
  natDegree_sum_le_of_forall_le _ _ fun r _ => (natDegree_smul_le ..).trans (natDegree_rule hp r)
include hp in
theorem natDegree_spread {g : Form} (hg : g ∈ columnwise) : (spread g basis p).natDegree ≤ 59 := by
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => (natDegree_smul_le ..).trans ?_
  refine natDegree_mul_le_of_le (m := 15) (n := 44) (natDegree_through (by norm_num) _) ((natDegree_prod_le ..).trans ?_)
  refine (sum_le_sum fun c _ => natDegree_pow_le_of_le _ (hp c.1)).trans ?_
  have := (hg m (mem_of_mem_erase hm)).1
  rw [← sum_mul]; omega
end Degrees
theorem natDegree_rows (col : Fin 236 → Fin 23 → Score) (x y) (r : Fin 146) :
    (poly (col (r.castLE (by norm_num))) + added x y r).natDegree ≤ 22 :=
  natDegree_add_le_of_degree_le (natDegree_poly _) (natDegree_through (by norm_num) _)
theorem natDegree_gaps (t : Start Γ) (col γ j q₁ q₂) :
    (gaps t col γ j q₁ q₂).1.natDegree ≤ 198 ∧ (gaps t col γ j q₁ q₂).2.natDegree ≤ 59 := by
  have hP (g) : (poly (col g)).natDegree ≤ 22 := natDegree_poly _
  have hp := natDegree_rows col t.2.2.2.1 t.2.2.2.2.2.2
  have a : (poly q₁).natDegree ≤ 182 := natDegree_poly q₁
  have b : (poly q₂).natDegree ≤ 58 := natDegree_poly q₂
  simp only [gaps]
  refine ⟨(natDegree_sub_le_of_le (m := 198) (n := 198) ?_ ?_).trans (by norm_num), ?_⟩
  · exact natDegree_mul_le_of_le (n := 182) natDegree_vanish.le ((natDegree_sub_le_of_le a (natDegree_maskOne hP j)).trans (by norm_num))
  · exact natDegree_rules hp γ
  · exact (natDegree_sub_le_of_le (natDegree_sub_le_of_le (natDegree_add_le_of_degree_le
      (natDegree_mul_le_of_le b natDegree_X_le) ((natDegree_C _).trans_le (Nat.zero_le _)))
      (natDegree_maskTwo hP j)) (natDegree_spread hp (laws_columnwise γ Γ.ρ t.2.1))).trans (by norm_num)

/-! ## The honest quotients -/
/-- For a witness that meets all constraints, the quotients of the honest prover leave no gap. -/
theorem honest_gaps (t : Start Γ) (col : Fin 236 → Fin 23 → Score) (γ : Mix) (j : Fin 6)
    (sum : overΩ (maskTwo X (fun g => poly (col g)) j) = 0)
    (solves : Solves Γ.ρ t.2.1 fun c => held col c + offset t.2.2.2.1 t.2.2.2.2.2.2 c) :
    let P (g) := poly (col g); let rows (r : Fin 146) := P (r.castLE (by norm_num)) + added t.2.2.2.1 t.2.2.2.2.2.2 r
    gaps t col γ j (coeffs 183 (maskOne X P j + γ.rules rows /ₘ vanish))
      (coeffs 59 (maskTwo X P j + spread (γ.laws Γ.ρ t.2.1) basis rows).divX) = 0 := by
  intro P rows
  have hP (g) : (P g).natDegree ≤ 22 := natDegree_poly _
  have hp (r) : (rows r).natDegree ≤ 22 := natDegree_rows ..
  have vals (r) (c : Fin 16) : (rows r).eval ((c.val + 1 : ℕ) : Score) = _ := rows_eval col _ _ r c
  refine Prod.mk_eq_zero.2 ⟨?_, ?_⟩
  · have dvd : vanish ∣ γ.rules rows := vanish_dvd fun c => by
      simp only [eval_rules, vals]
      exact sum_eq_zero fun r _ => by rw [solves.1 r c, smul_zero]
    have d : (maskOne X P j + γ.rules rows /ₘ vanish).natDegree < 183 :=
      Nat.lt_succ_of_le (natDegree_add_le_of_degree_le (natDegree_maskOne hP j) (by
        have := natDegree_rules hp γ
        rw [natDegree_divByMonic _ vanish_monic, natDegree_vanish]; omega))
    rw [poly_coeffs d, add_sub_cancel_left, sub_eq_zero]
    have := modByMonic_add_div (γ.rules rows) vanish
    rw [(modByMonic_eq_zero_iff_dvd vanish_monic).2 dvd, zero_add] at this
    rw [this]
  · set G := maskTwo X P j + spread (γ.laws Γ.ρ t.2.1) basis rows with hG
    have d : G.divX.natDegree < 59 := by
      have : G.natDegree ≤ 59 := natDegree_add_le_of_degree_le (natDegree_maskTwo hP j) (natDegree_spread hp (laws_columnwise _ _ _))
      rw [natDegree_divX_eq_natDegree_tsub_one]; omega
    have s : overΩ G = -(γ.laws Γ.ρ t.2.1).coeff 0 := by
      rw [hG, overΩ_add, sum, overΩ_spread (w := fun c => held col c + offset t.2.2.2.1 t.2.2.2.2.2.2 c) (laws_columnwise _ _ _) vals, eval_laws, sum_eq_zero fun l _ => by rw [solves.2 l, mul_zero]]
      ring
    show poly _ * X + C ((_ - overΩ (poly _ * X)) / 16) - maskTwo X P j - spread _ basis rows = 0
    rw [poly_coeffs d, eq_sub_of_add_eq (divX_mul_X_add G), overΩ_sub, s, overΩ_C, sub_sub_cancel, mul_div_cancel_left₀ _ sixteen_ne,
      sub_add_cancel, sub_sub, sub_self]

end Glaze.Game.At228.Argument
