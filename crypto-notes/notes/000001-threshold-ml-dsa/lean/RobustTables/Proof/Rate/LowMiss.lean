import RobustTables.Proof.Rate.SignWalk
import MoulinCores.Proof.Rate.Spans

/-! # The low bits of the key rarely spoil a pass -/
noncomputable section
namespace RobustTables.Rate
open Common Common.KeyOnly MoulinTables MoulinTables.Rate Function Classical Firm Real
open Finset hiding image
open MoulinCores (Chal bits)
open MoulinCores.Rate (exp_le_inv Spans keysSpan)
open scoped ENNReal
namespace LowMiss

/-- The test, as a function of the vector t. -/
def Near (t : Vec 6 Fq) (x : Pair) (c : Chal) : Prop := ∀ i, |(scale c (Common.low t) i : ℤ) - Row.three.step₂ * x.2 i| < 170000
theorem near_often {c : Chal} (hc : Fit c) : mean (unif (Vec 6 Fq)) (fun t => mean Row.three.table fun x => ind ¬ Near t x c) ≤ .ofReal 0.0045 := by
  let X (i) (z : Vec 6 Fq × Pair) : ℝ := (scale c (Common.low z.1) i : ℤ) + -1 * (Row.three.step₂ * z.2.2 i)
  have one (i) : mean (joint (unif (Vec 6 Fq)) fun _ => Row.three.table) (fun z => ind ((170000 : ℝ) ≤ |X i z|)) ≤ .ofReal (0.0045 / 1536) := by
    have t : Sub Row.three.table (fun x => x.2 i) 8 1 := fun θ => (mean_second _ _ i fun x => .ofReal (exp (θ * x))).trans_le (narrow_sub θ)
    refine (((challenge_sub hc i).joint fun _ => (t.scale _).scale (-1)).tail 170000 (θ := 15978 / 10 ^ 8) (by norm_num)).trans ?_
    have e := exp_le_inv 13 (f := 0.58) (c := 790000) (x := (15978 / 10 ^ 8) ^ 2 * (49 * (4096 ^ 2 + 126) +
      (-1) ^ 2 * (Row.three.step₂ ^ 2 * 8)) / 2 - 15978 / 10 ^ 8 * 170000)
      (by norm_num) (by norm_num [Row.step₂, Row.k₂, Row.n, q]) (by norm_num) (by norm_num)
    have e' : exp (49 / 1000) ≤ 1.06 := (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    rw [mul_one, ← ENNReal.ofReal_mul (exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul e' (mul_le_mul_of_nonneg_left e zero_le_two) (by positivity) (by norm_num)).trans (by norm_num))
  rw [← mean_joint _ (fun _ => Row.three.table) fun z => ind ¬ Near z.1 z.2 c]
  refine (mean_mono _ fun z _ => (ind_mono fun h => ?_).trans (ind_exists_le fun i => (170000 : ℝ) ≤ |X i z|)).trans ?_
  · obtain ⟨i, hi⟩ := not_forall.1 h
    exact ⟨i, by simpa only [X, neg_mul, one_mul, ← sub_eq_add_neg] using not_lt.1 hi⟩
  · rw [mean_sum]
    refine (sum_le_card_nsmul _ _ _ fun i _ => one i).trans_eq ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    norm_num
theorem at_secret (s : Pair) (sp : Spans s.1) : mean (unif (Rho × Mat)) (fun a => .ofReal (lowMiss (a, s))) ≤ .ofReal 0.0045 := by
  simp only [SignWalk.ofReal_lowMiss, mean_comm Row.three.table (given ballLaw Admitted)]
  rw [mean_comm]
  refine mean_le _ fun c hc => ?_
  have far := near_often (Worth.fit_of hc)
  rw [← keysSpan.2 s sp, mean_map] at far
  rw [mean_unif_prod]
  exact mean_le _ fun _ _ => far
theorem miss_le (key : Key) : ENNReal.ofReal (lowMiss key) ≤ 1 :=
  (SignWalk.ofReal_lowMiss key).trans_le (mean_le _ fun x _ => mean_ind_le_one _ fun c => ¬ NearLow key x c)
end LowMiss
open LowMiss

attribute [local irreducible] lowMiss in
theorem lowMissRare : LowMissRare := by
  have e (φ : Key → ℝ≥0∞) : mean (ideal Stock.key) φ = mean Stock.key fun s => mean (unif (Rho × Mat)) fun a => φ (a, s) := by
    rw [mean_comm]; simp only [ideal, mean_bind', mean_pure']
  rw [LowMissRare, e]
  have one (s : Pair) : mean (unif (Rho × Mat)) (fun a => ENNReal.ofReal (lowMiss (a, s))) ≤ 1 := mean_le_one _ fun a => miss_le (a, s)
  have := mean_le_add_bad Stock.key (B := fun s => ¬ Spans s.1) (g' := fun _ => .ofReal 0.0045) one fun s _ sp => at_secret s (not_not.1 sp)
  refine this.trans ?_
  rw [mean_const]
  refine (add_le_add_right keysSpan.1 _).trans ?_
  simp only [← Smoothing.ofReal_half_pow]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

end RobustTables.Rate
