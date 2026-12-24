import RobustTables.Proof.Rate.LowMiss
import Common.Tools.ChallengeLaw
import Common.Tools.ChallengeMomentBase
import Common.Tools.Rounding

/-! # The low bits of each key rarely spoil a pass

The signs of a challenge are fair, and the low bits have a size of at most 4,096. -/
noncomputable section
namespace RobustTables.Rate
open Common Common.KeyOnly MoulinTables MoulinTables.Rate Function Classical Firm Real
open Finset hiding image
open MoulinCores (Chal bits)
open MoulinCores.Rate (exp_le_inv)
open scoped ENNReal
namespace LowMiss
attribute [local irreducible] Challenge.ball Ball

/-- The uniform challenge. -/
abbrev flat : PMF Chal := PMF.uniformOfFinset Ball Ball_nonempty
theorem sum_ball_le (t : Fin 256 → ℝ) {y : ℝ} (h : ∀ k, t k ^ 2 ≤ y) : ∑ c ∈ Ball, exp (∑ k, (c k : ℝ) * t k) ≤ #Ball * exp (49 * y / 2) := by
  rw [card_Ball, Challenge.ball_eq, Challenge.sum_ball_exp]
  have one (S : Finset (Fin 256)) (hS : S ∈ powersetCard 49 (univ : Finset (Fin 256))) : ∏ k ∈ S, cosh (t k) ≤ exp (49 * y / 2) := by
    refine (prod_le_prod₀ (g := fun _ => exp (y / 2)) (fun _ _ => (cosh_pos _).le) fun k _ =>
      (cosh_le_exp_half_sq _).trans (exp_le_exp.2 (by linarith [h k]))).trans_eq ?_
    rw [prod_const, (mem_powersetCard.1 hS).2, ← exp_nat_mul]
    congr 1; push_cast; ring
  have := sum_le_card_nsmul _ _ _ one
  rw [card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [Nat.cast_mul, mul_comm (Nat.choose 256 49 : ℝ), mul_assoc, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left this (by positivity)
theorem flat_sub (t : Fin 256 → ℝ) {b : ℝ} (h : ∀ k, |t k| ≤ b) : Sub flat (fun c => ∑ k, (c k : ℝ) * t k) (49 * b ^ 2) 1 := fun θ => by
  have n0 : (#Ball : ℝ≥0∞) ≠ 0 := by exact_mod_cast Ball_nonempty.card_pos.ne'
  have s := sum_ball_le (fun k => θ * t k) (y := θ ^ 2 * b ^ 2) fun k => by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 (h k)).1 (abs_le.1 (h k)).2) (sq_nonneg _)
  rw [mean, tsum_eq_sum (s := Ball) fun c hc => by rw [PMF.uniformOfFinset_apply_of_notMem _ hc, zero_mul],
    sum_congr rfl fun c hc => by rw [PMF.uniformOfFinset_apply_of_mem _ hc], ← mul_sum, one_mul,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => (exp_pos _).le, ENNReal.inv_mul_le_iff n0 (ENNReal.natCast_ne_top _), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le (sum_congr rfl fun c _ => ?_) (s.trans_eq ?_))
  · rw [mul_sum]; exact congrArg _ (sum_congr rfl fun k _ => by ring)
  · congr 2; ring
/-- A coefficient of a product, as a form in the challenge. -/
theorem scale_form (v : Vec 6 ℤ) (i) : ∃ t : Fin 256 → ℝ, (∀ k, ∃ l, |t k| = |(v l : ℝ)|) ∧ ∀ c : Chal, ((scale c v i : ℤ) : ℝ) = ∑ k, (c k : ℝ) * t k := by
  refine ⟨fun k => (if i.modNat - k ≤ i.modNat then 1 else -1) * v (finProdFinEquiv (i.divNat, i.modNat - k)), fun k => ⟨finProdFinEquiv (i.divNat, i.modNat - k), ?_⟩, fun c => ?_⟩
  · rw [abs_mul]; split_ifs <;> simp
  · simp only [scale, ringMul, Int.cast_id]
    rw [← (Equiv.subLeft i.modNat).sum_comp, Int.cast_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [Equiv.subLeft_apply, sub_sub_cancel]
    split_ifs <;> push_cast <;> ring
theorem near_flat (t : Vec 6 Fq) : mean flat (fun c => mean Row.three.table fun x => ind ¬ Near t x c) ≤ .ofReal 0.0039 := by
  let X (i) (z : Chal × Pair) : ℝ := (scale z.1 (Common.low t) i : ℤ) + -1 * (Row.three.step₂ * z.2.2 i)
  have one (i) : mean (joint flat fun _ => Row.three.table) (fun z => ind ((170000 : ℝ) ≤ |X i z|)) ≤ .ofReal (0.0039 / 1536) := by
    have s : Sub Row.three.table (fun x => x.2 i) 8 1 := fun θ => (mean_second _ _ i fun x => .ofReal (exp (θ * x))).trans_le (narrow_sub θ)
    obtain ⟨w, hw, e⟩ := scale_form (Common.low t) i
    have c : Sub flat (fun c => ((scale c (Common.low t) i : ℤ) : ℝ)) (49 * 4096 ^ 2) 1 := by
      simp only [e]
      refine flat_sub w fun k => ?_
      obtain ⟨l, hl⟩ := hw k
      rw [hl]; exact_mod_cast size_le_iff_abs.1 (size_low_le t) l
    refine ((c.joint fun _ => (s.scale _).scale (-1)).tail 170000 (θ := 15978 / 10 ^ 8) (by norm_num)).trans ?_
    have e := exp_le_inv 13 (f := 0.58) (c := 790000) (x := (15978 / 10 ^ 8) ^ 2 * (49 * 4096 ^ 2 +
      (-1) ^ 2 * (Row.three.step₂ ^ 2 * 8)) / 2 - 15978 / 10 ^ 8 * 170000)
      (by norm_num) (by norm_num [Row.step₂, Row.k₂, Row.n, q]) (by norm_num) (by norm_num)
    rw [mul_one, one_mul]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left e zero_le_two).trans (by norm_num))
  rw [← mean_joint _ (fun _ => Row.three.table) fun z => ind ¬ Near t z.2 z.1]
  refine (mean_mono _ fun z _ => (ind_mono fun h => ?_).trans (ind_exists_le fun i => (170000 : ℝ) ≤ |X i z|)).trans ?_
  · obtain ⟨i, hi⟩ := not_forall.1 h
    exact ⟨i, by simpa only [X, neg_mul, one_mul, ← sub_eq_add_neg] using not_lt.1 hi⟩
  · rw [mean_sum]
    refine (sum_le_card_nsmul _ _ _ fun i _ => one i).trans_eq ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    norm_num
theorem near_ball (t : Vec 6 Fq) : mean ballLaw (fun c => mean Row.three.table fun x => ind ¬ Near t x c) ≤ .ofReal 0.004 := by
  refine (mean_le_add_excess ballLaw flat fun c => mean_ind_le_one ..).trans ((add_le_add (near_flat t) ((excess_comm ..).trans_le excess_ballLaw)).trans ?_)
  have : (1 / 2 ^ 400 : ℝ≥0∞) ≤ 1 / 2 ^ 20 := ENNReal.div_le_div_left (pow_le_pow_right₀ one_le_two (by norm_num)) _
  refine (add_le_add_right this _).trans ?_
  rw [← Smoothing.ofReal_half_pow, ← ENNReal.ofReal_add (by norm_num) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
theorem share_ge : ENNReal.ofReal 0.135 ≤ ballLaw.toOuterMeasure {c | Admitted c} := by
  refine Witness.challengesPass.trans ?_
  rw [← mean_ind, ← mean_ind, ballLaw, Common.mean_map']
  exact mean_ind_mono _ fun _ _ h => h.2
end LowMiss
open LowMiss

/-- The share that reads the low bits is at most 0.03 for each key. -/
theorem lowMiss_le (key : Key) : lowMiss key ≤ 0.03 := by
  refine (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 ?_
  rw [SignWalk.ofReal_lowMiss, mean_comm]
  refine ((ratioLe_given_of_le share_ge).mean_le _).trans ((mul_le_mul_right (near_ball key.pub.2) _).trans ?_)
  rw [← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

end RobustTables.Rate
