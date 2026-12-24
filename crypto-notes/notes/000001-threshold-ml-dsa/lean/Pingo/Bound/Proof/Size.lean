import Pingo.Bound.Statement.Size
import Pingo.Bound.Proof.Loss
import Pingo.Bound.Proof.Size.Far
import Pingo.Bound.Proof.Size.Rows0
import Pingo.Bound.Proof.Size.Rows1
import Pingo.Bound.Proof.Size.Rows2
import Pingo.Bound.Proof.Size.Rows3
/-! # Pingo: the size of `Z` and of the tail -/
set_option exponentiation.threshold 700
noncomputable section
namespace Pingo.Bound.Proof
open Glaze.Proof Pingo.Scores Pingo.Bound.Size
open Pingo.Coin (rows)
open scoped ENNReal

lemma rows_checked : ∀ x ∈ lines, ∃ A, check x.1 (100 * x.2.lack3 + 49) A = true := by
  intro x hx
  simp only [lines, rows, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨_, row0⟩, ⟨_, row1⟩, ⟨_, row2⟩, ⟨_, row3⟩, ⟨_, row4⟩, ⟨_, row5⟩, ⟨_, row6⟩, ⟨_, row7⟩, ⟨_, row8⟩, ⟨_, row9⟩,
    ⟨_, row10⟩, ⟨_, row11⟩, ⟨_, row12⟩, ⟨_, row13⟩, ⟨_, row14⟩, ⟨_, row15⟩]

theorem rowLack : RowLack := by
  intro x hx
  obtain ⟨A, h⟩ := rows_checked x hx
  have a := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) (check_sound h)
  have l : (x.2.lack3 : ℝ) ≤ 261 := by exact_mod_cast (show ∀ x ∈ lines, x.2.lack3 ≤ 261 by decide) x hx
  have p := ENNReal.toReal_nonneg (a := worst x.1 lackMean)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_natCast] at a
  push_cast at a
  rw [rowZ, bits_lit]
  constructor <;> linarith

theorem rowTail' : RowTail := by
  intro ρ h
  have a := ENNReal.toReal_mono (by finiteness) (tail_le h)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at a
  rw [rowTail, bits_lit]
  norm_num at a ⊢
  linarith

theorem ownLack : OwnLack := by
  intro x hx t h z a1 a2
  refine ⟨h, le_trans ?_ (rowLack x hx).2, a1, a2⟩
  exact mul_le_mul (realCaps h.caps).Qa (by linarith) (by linarith [h.Z]) (by norm_num)

theorem finite : Finite := fun _ h => ⟨Scores.Proof.worst_ne_top h, ne_top_of_le_ne_top (by finiteness) (tail_le h)⟩

lemma far_envelope {ρ : Coin.Row} (hρ : ρ ∈ rows) {h : ℕ} (hh : h ≤ 17) {m : ℤ} (hm : m * Coin.delta ≤ 33) :
    Common.mean (Common.indep fun _ : Fin h => pi1 (Relation.dev ρ)) (fun n =>
      Common.ind (∃ i, 30 * Relation.dev ρ < |n i * Coin.delta + Relation.dev ρ ^ 2 / 2|) *
        (.ofReal (Real.exp (Coin.delta * (m + ∑ i, n i : ℤ))) + 1)) ≤ .ofReal (Glaze.Terms.bits 571) := by
  obtain ⟨b1, b2⟩ := (show ∀ ρ ∈ rows, 15 * 2 ^ 14 ≤ ρ.Bt ∧ ρ.Bt ≤ 45 * 2 ^ 14 by decide) ρ hρ
  have a := far_sum b1 b2 hh Scores.Proof.delta_pos.le le_rfl (Scores.Proof.mean_pi1 _)
  have b := far_sum b1 b2 hh le_rfl Scores.Proof.delta_pos.le (by unfold rise; simp)
  have e (n : Fin h → ℤ) : ENNReal.ofReal (Real.exp (Coin.delta * (m + ∑ i, n i : ℤ))) = ex m * ∏ i, rise Coin.delta (n i) := by
    rw [show ENNReal.ofReal _ = ex (m + ∑ i, n i) from rfl, ex_add]
    simp only [ex, rise, Int.cast_sum, Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  have c : ex m ≤ 2 ^ 48 := by
    rw [ex, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow zero_le_two, ← Real.exp_log two_pos, ← Real.exp_nat_mul]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by push_cast; linarith [Real.log_two_gt_d9]))
  simp only [rise, zero_mul, Real.exp_zero, ENNReal.ofReal_one, Finset.prod_const_one, mul_one] at b
  simp only [e, mul_add, mul_one, mul_left_comm _ (ex m), Common.mean_add, Common.mean_mul]
  refine (add_le_add (mul_le_mul' c a) b).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (bits_pos _).le, bits_lit,
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_add (a := 2⁻¹ ^ 630) (b := 2⁻¹ ^ 630) (by finiteness) (by finiteness),
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

theorem farTerms : FarTerms := by
  intro ρ hρ h hh k hk bottom
  have e := eps_pos
  have p := bits_pos 21.5
  refine (mul_le_mul_right (Common.mean_le (c := .ofReal (1 + Coin.eps) * .ofReal (Glaze.Terms.bits 571)) _ fun top ht => ?_) _).trans ?_
  · obtain ⟨m, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ht
    have t : ((∑ j, m j : ℤ) : ℝ) * Coin.delta ≤ 33 := by
      rw [Int.cast_sum, Finset.sum_mul]
      refine (sum_le_count (c := 4.1) (by norm_num)
        (fun j => Scores.Proof.support_topLaw (Scores.Proof.tuned_of hρ) _ fun z => hm ?_) hk).trans (by norm_num)
      rw [Common.indep_apply]; exact Finset.prod_eq_zero (Finset.mem_univ j) z
    refine le_trans (Common.mean_mono _ fun n _ => ?_) ((Common.mean_mul _ _ _).trans_le (mul_le_mul_right (far_envelope hρ hh t) _))
    have l := ((Coin.Proof.lack ρ (pure (∑ i, n i))).1 (∑ j, m j) (bottom (∑ j, m j))).2.1
    rw [plus_eq, Common.mean_pure'] at l
    rw [mul_left_comm]
    exact mul_le_mul_right (l.trans (mul_le_mul_right (add_le_add ((gate_le (Int.natCast_nonneg _) _).trans_eq (one_mul _))
      (Scores.Proof.deltaMinus_le ρ _ _)) _)) _
  · rw [← ENNReal.ofReal_pow (by linarith), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      mul_comm _ (1 + Coin.eps)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (Scores.Proof.factor_le (f := 8) (by norm_num)) (bits_pos _).le).trans ?_)
    rw [bits_lit, bits_lit]; norm_num

end Pingo.Bound.Proof
