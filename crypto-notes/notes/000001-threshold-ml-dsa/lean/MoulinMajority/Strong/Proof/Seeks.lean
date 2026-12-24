import MoulinMajority.Strong.Proof.Passing
import Common.Tools.OracleTable
/-! # The search for a passing value seldom fails -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong
open Classical Function Finset
open Common.Hop (bind_true)
open scoped ENNReal
set_option exponentiation.threshold 500
attribute [local irreducible] sampleInBall Moulin.Proof.Filter

def misses (n : ℕ) : P Bool := (fun b : Prop => decide b) <$> ((· = none) <$> seek (fun _ => none) n)
theorem misses_succ (n : ℕ) : misses (n + 1) =
    .draw (unif Out) fun o => .ask (take 48 o) fun y => if Filter (sampleInBall y) then pure false else misses n := by
  refine congrArg (Prog.draw _) (funext fun o => congrArg (Prog.ask _) (funext fun y => ?_))
  show (fun b : Prop => decide b) <$> ((· = none) <$> (if Filter (sampleInBall y) then pure (some (o, sampleInBall y)) else seek (fun _ => none) n : P _)) = _
  split_ifs
  · simp only [map_pure, reduceCtorEq, decide_false]
  · rfl
theorem misses_le (n : ℕ) : ∀ T : Tab fun _ : Bytes => Out, T.size + n ≤ 4096 →
    lazy (fun _ => unif Out) (misses n) T true ≤ (ENNReal.ofReal 0.9401 + 4096 / 2 ^ 384) ^ n := by
  induction n with
  | zero => exact fun _ _ => (PMF.coe_le_one _ _).trans_eq (pow_zero _).symm
  | succ n ih =>
    intro T hT
    set ε : ℝ≥0∞ := ENNReal.ofReal 0.9401 + 4096 / 2 ^ 384
    have cast : T.size + 1 + n ≤ 4096 := by rw [add_right_comm, add_assoc]; exact_mod_cast hT
    have step (o : Out) : lazy (fun _ => unif Out) (.ask (take 48 o) fun y => if Filter (sampleInBall y) then pure false else misses n) T true ≤
        (.ofReal 0.9401 + ind (take 48 o ∈ T.dom)) * ε ^ n := by
      rcases h : T (take 48 o) with _ | y
      · generalize take 48 o = x at h ⊢
        rw [lazy_ask_none _ h, bind_true, avg_eq_mean]
        refine (mean_mono _ (g' := fun y => ind (¬ Filter (sampleInBall y)) * ε ^ n) fun y _ => ?_).trans ?_
        · split_ifs with c
          · exact (PMF.pure_apply_of_ne false true (by decide)).trans_le zero_le
          · have := Tab.size_update_le T x y
            exact (ih _ ((add_le_add (by convert this) le_rfl).trans cast)).trans ((one_mul _).ge.trans (mul_le_mul_left (ind_pos c).ge _))
        · simp only [mul_comm _ (ε ^ n), mean_mul]
          exact mul_le_mul_right (((mean_ind ..).trans_le passing).trans le_self_add) _
      · rw [lazy_ask_some _ h, ind_pos (show take 48 o ∈ T.dom by simp [Tab.dom, h])]
        refine le_trans ?_ (le_mul_of_one_le_left' le_add_self)
        split_ifs
        · exact (PMF.pure_apply_of_ne false true (by decide)).trans_le zero_le
        · exact ih _ ((add_le_add le_self_add le_rfl).trans cast)
    rw [misses_succ, lazy_draw, bind_true, avg_eq_mean]
    refine (mean_mono _ fun o _ => step o).trans ?_
    simp only [mul_comm _ (ε ^ n), mean_mul]
    rw [pow_succ, mean_add, mean_const]
    refine mul_le_mul_right (add_le_add le_rfl ((mean_take_set 48 (by omega) T.dom 4096 (le_self_add.trans hT)).trans_eq ?_)) _
    norm_num
theorem seeks : Seeks := by
  rw [Seeks, KeyOnly.Pr_eq]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((misses_le 4096 (fun _ => none) (by simp [Tab.size, Tab.dom])).trans ?_)
  have : ENNReal.ofReal 0.9401 + 4096 / 2 ^ 384 ≤ .ofReal 0.9402 := by
    rw [show (4096 / 2 ^ 384 : ℝ≥0∞) = .ofReal (4096 / 2 ^ 384) by rw [ENNReal.ofReal_div_of_pos (by positivity)]; simp,
      ← ENNReal.ofReal_add (by norm_num) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (4096 / 2 ^ 384 : ℝ) ≤ 4096 / 2 ^ 30 := div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    linarith [show (0.9401 + 4096 / 2 ^ 30 : ℝ) ≤ 0.9402 by norm_num]
  refine (pow_le_pow_left' this _).trans ?_
  rw [← ENNReal.ofReal_pow (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show (4096 : ℕ) = 102 * 40 + 16 by norm_num, pow_add, pow_mul, show (360 : ℕ) = 9 * 40 by norm_num, pow_mul, ← one_pow 40, ← div_pow]
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))).trans
    (pow_le_pow_left₀ (by positivity) (by norm_num) _)
end MoulinMajority.Strong
