import Ml87.Glaze.Centred.Game.Proof.Argument.Mixes
-- A copy of `Glaze.Centred.Game.Proof.Argument.Points` at the constants of ML-DSA-87.
/-! # The six points -/
noncomputable section
namespace Glaze.Game.Argument
open Common hiding Vec
open Polynomial Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting}

/-- True values turn the identities into values of the gaps. -/
theorem identities_iff (t : Start Γ) (col) (γ : Fin 5 → Mix) (q : Quotients) (e : Fin 6 → Score) :
    Identities t γ q e (fun i g => (poly (col (g.castLE (by norm_num)))).eval (e i)) ↔
      ∀ j i, (gaps t col (γ j) j (q.1 j) (q.2 j)).1.eval (e i) = 0 ∧ (gaps t col (γ j) j (q.1 j) (q.2 j)).2.eval (e i) = 0 := by
  refine forall_congr' fun j => forall_congr' fun i => ?_
  have c (g : Fin 224) (h : g.val < 221) : Values.col (fun i (g : Fin 221) => (poly (col (g.castLE (by norm_num)))).eval (e i), 0) i g =
      (poly (col g)).eval (e i) := dif_pos h
  have r (r : Fin 146) := c (r.castLE (by norm_num)) (r.2.trans (by norm_num))
  simp only [gaps, eval_sub, eval_add, eval_mul, eval_X, eval_C, eval_maskOne, eval_maskTwo, eval_rules, eval_spread, r, maskOne_congr _ c,
    maskTwo_congr _ c, sub_sub, sub_eq_zero]

/-- A uniform value lies in a set of `k` values with chance `k/P`, at each place. -/
theorem place_mem {n : ℕ} (i : Fin n) (S : Set Score) (k : ℕ) (h : S.encard ≤ k) :
    mean (Common.unif (Fin n → Score)) (fun e => ind (e i ∈ S)) ≤ k / prime := by
  rw [unif_pi, mean_each_update _ i, ← card_score]
  simp only [update_self, mean_const]
  exact mean_unif_set S k h

theorem points_fail : mean (Common.unif (Fin 6 → Score)) (fun e => ind (¬ (Injective e ∧ ∀ i, 2 ^ 20 ≤ (e i).val))) ≤ 2⁻¹ ^ 20 := by
  have pair (x : Fin 6 × Fin 6) : mean (Common.unif (Fin 6 → Score)) (fun e => ind (x.1 ≠ x.2 ∧ e x.1 = e x.2)) ≤ (prime : ℝ≥0∞)⁻¹ := by
    rw [← card_score]
    refine once_on_lines (G := Fin 6 → Score) (fun a : Score => Pi.single x.1 a) (fun e => x.1 ≠ x.2 ∧ e x.1 = e x.2) fun e a a' ha ha' => ?_
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne ha.1.symm] at ha ha'
    exact add_left_cancel (ha.2.trans ha'.2.symm)
  have small (i : Fin 6) : mean (Common.unif (Fin 6 → Score)) (fun e => ind ((e i).val < 2 ^ 20)) ≤ (2 ^ 20 : ℕ) / prime := by
    refine place_mem i {x | x.val < 2 ^ 20} _ ?_
    refine (Set.encard_le_encard_of_injOn (f := ZMod.val) (t := Set.Iio (2 ^ 20)) (fun _ h => h) (ZMod.val_injective _).injOn).trans ?_
    rw [← coe_range, Set.encard_coe_eq_coe_finsetCard, card_range]
  calc _ ≤ mean (Common.unif (Fin 6 → Score)) fun e => ind ((∃ x ∈ (univ : Finset (Fin 6 × Fin 6)), x.1 ≠ x.2 ∧ e x.1 = e x.2) ∨
        ∃ i ∈ (univ : Finset (Fin 6)), (e i).val < 2 ^ 20) := mean_ind_mono _ fun e _ h => by
        by_contra c
        rw [not_or] at c
        exact h ⟨fun a b e => by_contra fun ne => c.1 ⟨(a, b), mem_univ _, ne, e⟩, fun i => not_lt.1 fun lt => c.2 ⟨i, mem_univ _, lt⟩⟩
    _ ≤ ∑ _x : Fin 6 × Fin 6, (prime : ℝ≥0∞)⁻¹ + ∑ _i : Fin 6, ((2 ^ 20 : ℕ) : ℝ≥0∞) / prime := (mean_ind_or_le ..).trans (add_le_add
        ((mean_ind_exists_le ..).trans (sum_le_sum fun x _ => pair x)) ((mean_ind_exists_le ..).trans (sum_le_sum fun i _ => small i)))
    _ = (((36 + 6 * 2 ^ 20 : ℕ) : ℝ≥0∞) / prime) ^ 1 := by
        simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv, pow_one]
        push_cast; ring
    _ ≤ _ := power_le (by decide +kernel)

theorem points_pass : 2⁻¹ ≤ (Common.unif (Fin 6 → Score)).toOuterMeasure {e | Injective e ∧ ∀ i, 2 ^ 20 ≤ (e i).val} := by
  have h := mean_ind_add_not (Common.unif (Fin 6 → Score)) fun e => Injective e ∧ ∀ i, 2 ^ 20 ≤ (e i).val
  have half : (2⁻¹ : ℝ≥0∞) ^ 20 ≤ 2⁻¹ := (pow_le_pow_right_of_le_one' (by simp) (by norm_num : 1 ≤ 20)).trans (pow_one _).le
  rw [← mean_ind, ← ENNReal.add_le_add_iff_right (a := 2⁻¹) (by simp), ENNReal.inv_two_add_inv_two, ← h]
  exact add_le_add le_rfl (points_fail.trans half)

/-- Six points are rarely all roots of a polynomial of degree 189 that is not zero. -/
theorem six_roots (t : Start Γ) (q : Quotients) {f : Score[X]} (ne : f ≠ 0) (d : f.natDegree ≤ 189) :
    mean (Ora₃.points t q).law (fun e => ind (∀ i, f.eval (e i) = 0)) ≤ 2⁻¹ ^ 217 := by
  have one : mean (Common.unif Score) (fun x => ind (f.eval x = 0)) ≤ (189 : ℕ) / prime := by
    rw [← card_score]
    refine (mean_ind_mono _ fun x _ h => ?_).trans (mean_unif_set (f.roots.toFinset : Set Score) 189 ?_)
    · exact mem_coe.2 (Multiset.mem_toFinset.2 ((mem_roots ne).2 h))
    · rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' f).trans d)
  refine ((ratioLe_given_of_le points_pass).mean_le _).trans ?_
  refine (mul_le_mul_right ((all_places (fun _ x => f.eval x = 0) fun _ => one).trans (power_le (k := 218) (by decide +kernel))) _).trans ?_
  rw [inv_inv, pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

theorem points : Points := by
  refine fun Γ t col γ q => ⟨identities_iff t col γ q, fun ⟨j, ne⟩ => ?_⟩
  have d := natDegree_gaps t col (γ j) j (q.1 j) (q.2 j)
  by_cases z : (gaps t col (γ j) j (q.1 j) (q.2 j)).1 = 0
  · exact (mean_ind_mono _ fun e _ h i => ((identities_iff ..).1 h j i).2).trans
      (six_roots t q (fun z' => ne (Prod.ext z z')) (d.2.trans (by norm_num)))
  · exact (mean_ind_mono _ fun e _ h i => ((identities_iff ..).1 h j i).1).trans (six_roots t q z d.1)

end Glaze.Game.Argument
