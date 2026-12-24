import Pingo.Game.Looped
import Pingo.Witness.Small
import Pingo.Scores.Witness.Meets

/-! # Pingo: the premises of the loop can be met, and the depth is needed -/
noncomputable section
namespace Pingo.Witness
open Classical Finset Real Common JointTest Pingo.Coin Relation Scores Pingo.Looped
open scoped ENNReal

/-- At the first row, with two corrupt parties and strings that are not void, some family with the loop at the depth 5 and 2,112 trials
has the premises of the game on attempts, and some deal and key are good. The proof takes exact draws and the zero key, and hands out
the whole deal. -/
theorem looped_met : ∃ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active), Γ.row ∈ rows ∧
    #C = Γ.row.f ∧ (∀ w, ¬ Γ.tw.void w) ∧ (∃ d k, Good Γ C h d k) ∧ price 5 2112 ≤ 1 + 2⁻¹ ^ 89 ∧ (looped C h some 5 2112).Meets
      (Good Γ C h) (figures Γ.row ((rowZ Γ.row + 2⁻¹ ^ 118) * price 5 2112) 26900 (rowTail Γ.row + Γ.row.f * 2 ^ (-169.9 : ℝ))) := by
  obtain ⟨tw, live, -, R⟩ := Scores.Witness.rotations_met
  obtain ⟨A, hA⟩ := JointTest.Witness.good_exists
  obtain ⟨row, -, pass⟩ := Scores.Witness.part_passes
  let Γ : Family := ⟨Scores.Witness.row, counting 5 (by norm_num [prime]), tw, exact Scores.Witness.row tw, Unit,
    pure (0, (), fun _ _ => Scores.Witness.part), .spec 3 20250⟩
  let C : Finset (Party Γ) := ({0, 1} : Finset (Fin 5))
  let h : Handed Γ := ⟨Dealt Γ, id, (·.1), (·.2), fun d T => ∑ i ∈ T.1 \ C, (d.2 i T.1).pair - JointTest.real 0,
    fun d T => ∑ i ∈ T.1 \ C, (d.2 i T.1).share - modq (0 : Pair).1⟩
  have c : #C = Γ.row.f := card_pair (show (0 : Fin 5) ≠ 1 by decide)
  obtain ⟨l, t⟩ := fromRotations Γ C row c.le R
  refine ⟨Γ, C, h, show 0 < 3 by norm_num, row, c, live, ⟨((), fun _ _ => Scores.Witness.part), ((0, A), 0),
    ⟨rfl, fun _ _ => rfl, fun _ => (add_sub_cancel _ _).symm, fun _ => (add_sub_cancel _ _).symm, fun _ _ _ => pass⟩, hA⟩,
    (Game.Looped.depthsHold.2.2 5 2112 (by norm_num)).2, Game.Looped.loopedMeets Γ C h _ _ _ _ 5 2112 row rfl c.le ?_ (by norm_num) (by norm_num) ?_
      l t R.own ((Game.Looped.depthsHold.2.1 (_, 5) List.mem_cons_self).2 5 le_rfl) (by norm_num)⟩
  · rw [rowZ, add_assoc]; exact le_add_of_nonneg_right (by positivity)
  · rw [rowTail]; positivity

/-- On each row, the counts and figures of `numbers_met` also meet the caps at `Z` times the price of the loop at the depth 14. -/
theorem looped_numbers {ρ : Row} {x} (line : (ρ, x) ∈ Bound.lines) : Deep ρ 14 ∧ Budget.OnLine
    ⟨2 ^ 128, 2 ^ 80, 2 ^ 62, 2 ^ 77, 2 ^ 45, 2 ^ 64, 2 ^ 64⟩ (ρ, x) ((1 + 1 / 2 ^ 48) * price 14 1048640) (1 / 2 ^ 200) := by
  obtain ⟨k, hk⟩ := (show ∀ r ∈ rows, ∃ k ∈ depths, (r, k) ∈ rows.zip depths by decide +kernel) ρ (List.of_mem_zip line).1
  obtain ⟨a, b⟩ := Game.Looped.depthsHold.2.1 _ hk.2
  obtain ⟨p, q⟩ := Game.Looped.depthsHold.2.2 14 1048640 (by norm_num)
  have lack : (127 : ℝ) ≤ x.lack3 := by exact_mod_cast (show ∀ x ∈ Bound.lines, 127 ≤ x.2.lack3 by decide) _ line
  exact ⟨b 14 a, { (numbers_met line []).2.2.2.2.2 with lack := ⟨by linarith, by push_cast; linarith⟩ }⟩

namespace Against
/-- Early values that point against the key, in the highest shell. -/
def early : Early := ⟨0, fun | .dir t => if t = Fin.last 256 then -2 ^ 13 else 0 | .u => 0⟩
theorem spin_zero (k) : spin (0 : Fin 256 → ℤ) (Relation.whole early.kappa) k = 0 := by simp [spin]
theorem proper : early.Proper Scores.Witness.row 0 := ⟨by simp [Early.a, early], by simp [spin_zero]⟩
theorem slack_nonneg : 0 ≤ slack Scores.Witness.row := Int.sqrt_nonneg _
theorem upper : 582 ≤ upperEnd Scores.Witness.row 0 (still.matrix ()) 0 early := by
  have ψ : early.product Scores.Witness.row 0 (still.matrix ()) = -(398162 * 2 ^ 37) := by
    rw [Early.product, Fin.sum_univ_castSucc]
    simp only [keyOf, Fin.snoc_castSucc, Fin.snoc_last, padOf, spin_zero, zero_mul, sum_const_zero]
    rw [show ((Scores.Witness.row.Bt : ℤ) ^ 2 - ∑ _k : Fin 256, 0 ^ 2) = 398162 * 398162 by simp [Scores.Witness.row], Int.sqrt_eq]
    simp [still, Early.a, early]
  have := slack_nonneg
  rw [upperEnd, ψ, show early.top 0 = 15 by decide +kernel, Int.le_ediv_iff_mul_le (by norm_num)]
  change _ ≤ slack Scores.Witness.row - 7374370726287385786 + 98377 * _
  norm_num; linarith
theorem lower : lowerEnd Scores.Witness.row 0 (still.matrix ()) 0 early ≤ 0 := neg_nonpos.2 (Int.ediv_nonneg
  (add_nonneg (add_nonneg slack_nonneg (Nat.cast_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))) (by norm_num))

theorem within {Γ : Family} (h : Γ.row = Scores.Witness.row) {C : Finset (Party Γ)} {A : Team Γ} (ω) (two : #(A.1 ∩ C) = 2)
    (hM : ∀ w, Γ.tw.matrix w = still.matrix ()) (hσ : ∀ w, Γ.tw.shift w = 0) :
    Γ.row.v0 - roof C A (fun _ => some early) ω 0 ≤ -700 ∧ -700 < Γ.row.v1 - ground C A (fun _ => some early) ω 0 := by
  simp only [roof, ground, Option.elim, hM, hσ, sum_const, two, two_nsmul]
  have := upper; have := lower
  rw [h, show (Scores.Witness.row.v0 : ℤ) = 396 from rfl, show (Scores.Witness.row.v1 : ℤ) = 2612 from rfl]
  omega

/-- At the first row, no trial at the depth 2 covers the ideal mass at `-700`. -/
theorem short {Γ : Family} (h : Γ.row = Scores.Witness.row) (C : Finset (Party Γ)) (A : Team Γ) (e c ω) :
    (1 + 2⁻¹ ^ 90) * ((2 ^ 2 + 1) * trial C A e c 2 (some (ω, -700))) < unif _ ω * upsilonInf (honest C A) (-700) := by
  obtain ⟨d0, d1⟩ := Scores.Proof.delta_mem
  have e0 := Coin.Proof.eps_pos; have e1 := Scores.Proof.eps_mem.2
  have r0 := Coin.Proof.rho_pos; have r1 := Coin.Proof.rho_lt_one
  have r2 : rho ≤ 0.998 := Coin.Proof.le_rhoHi.trans (by norm_num [Coin.Proof.rhoHi])
  have r3 : 0.997 ≤ rho := le_trans (by norm_num [Coin.Proof.rhoLo]) Coin.Proof.rhoLo_le
  rw [Game.Looped.trial_apply, mul_left_comm]
  refine ENNReal.mul_lt_mul_right (PMF.mem_support_uniformOfFintype _) (PMF.apply_ne_top _ _) (lt_of_le_of_lt (mul_le_mul_right
    (chernoff _ _ (-40) 19 (y := -8) (fun n => ?_) ?_) _) (lt_of_lt_of_le ?_ (Game.Looped.le_upsilonInf _ _ _)))
  · by_cases h : -188 < n
    · rw [if_neg fun a => by omega, Row.coinLaw, Coin.Proof.coinLaw_apply, if_neg fun a => by omega,
        Coin.Proof.digitsLaw_zero _ _ (.inl (by omega))]
      simp
    have a : (n : ℝ) ≤ -188 := by exact_mod_cast not_lt.1 h
    have b : coinInf (-700 - n) ≤ 1 := (Coin.Proof.within_coinInf _).2.trans (ENNReal.ofReal_le_one.2 (by
      have : rho ^ (-700 - n) ≤ rho ^ (256 * -2 : ℤ) := Coin.Proof.rho_anti (by omega)
      rw [zpow_mul, show rho ^ (256 : ℤ) = 2⁻¹ from (zpow_natCast rho 256).trans Coin.Proof.rho_pow] at this
      norm_num at this
      rw [geometric]
      nlinarith [zpow_pos r0 (-700 - n), mul_le_mul_of_nonneg_left this (sub_pos.2 r1).le]))
    refine (add_le_add (PMF.coe_le_one _ _) (show _ ≤ 1 by split_ifs; exacts [b, zero_le])).trans ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one zero_le_one]
    exact ENNReal.ofReal_le_ofReal (le_trans (by nlinarith) (add_one_le_exp _))
  · have q : (spent Γ.row (40 : ℕ) : ℝ) ≤ 11 := by
      rw [h]; exact_mod_cast (by decide +kernel : spent Scores.Witness.row (40 : ℕ) ≤ 11)
    refine sub_le_iff_le_add.2 (le_trans (mul_le_mul_of_nonneg_right ?_ (by nlinarith [sq_nonneg (dev Γ.row), abs_nonneg (-40 : ℝ)]))
      ((spent_ge Γ.row 40 (s := -40) (by norm_num)).trans (q.trans (by norm_num))))
    rw [Fintype.card_coe]; exact_mod_cast (card_le_card sdiff_subset).trans_eq A.2
  · have a := exp_le_half (x := 8) (n := 11) (by norm_num)
    have b : 1 ≤ rho ^ (-700 : ℤ) := by simpa using Coin.Proof.rho_anti (show (-700 : ℤ) ≤ 0 by norm_num)
    rw [show (1 + 2⁻¹ ^ 90 : ℝ≥0∞) = .ofReal (1 + 2⁻¹ ^ 90) by
      rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat], ← ENNReal.ofReal_mul (by positivity), geometric]
    generalize rho ^ (-700 : ℤ) = y at b
    have c : 0.002 ≤ (1 - rho) * y := by nlinarith
    exact (ENNReal.ofReal_lt_ofReal_iff (by nlinarith)).2 (by nlinarith [exp_pos (-8 : ℝ)])
end Against

/-- Control: at the first row, two cheaters who know the rotation make the total `-700` safe, and a trial at the depth 2 does not cover
its ideal mass. -/
theorem depth_needed : ∃ (Γ : Family) (C : Finset (Party Γ)) (A : Team Γ) (e : _) (c : Challenge) (ω : _) (v : ℤ), Γ.row ∈ rows ∧
    #C ≤ Γ.row.f ∧ Nearby Γ.tw ∧ Safe C A e ω c v ∧
    (1 + 2⁻¹ ^ 90) * ((2 ^ 2 + 1) * trial C A e c 2 (some (ω, v))) < unif _ ω * upsilonInf (honest C A) v := by
  let Γ : Family := ⟨Scores.Witness.row, counting 5 (by norm_num [prime]), still, exact Scores.Witness.row still, Unit,
    pure (0, (), fun _ _ => empty), .spec 3 20250⟩
  let C : Finset (Party Γ) := ({0, 1} : Finset (Fin 5))
  let A : Team Γ := ⟨({0, 1, 2} : Finset (Fin 5)), rfl⟩
  have AC : #(A.1 ∩ C) = 2 := (congrArg card (inter_eq_right.2 (insert_subset_insert _ (singleton_subset_iff.2
    (mem_insert_self ..))))).trans (card_pair (show (0 : Fin 5) ≠ 1 by decide))
  exact ⟨Γ, C, A, fun _ => some Against.early, 0, fun _ => (), -700, Scores.Witness.part_passes.1, card_le_two,
    fun w v y => ((still_fit w).2 v y).trans (mul_le_mul_of_nonneg_right (by norm_num [Squares.close, near]) (norm_nonneg y)),
    ⟨fun _ _ => ⟨id, _, rfl, Against.proper⟩, Against.within rfl _ AC (fun _ => rfl) fun _ => rfl⟩, Against.short rfl ..⟩
end Pingo.Witness
