import RoomLocal.Proof.Lift
import RoomLocal.Proof.LiftSize
import Common.Tools.GaussTail
/-! # The lift: a game that meets the premise, and controls

One game serves a witness and a control. Its matrix is zero, so `t` is the second part of the integer part, and its event is that the first value of `t` is 0. -/
noncomputable section
namespace RoomLocal.Witness
open Classical Common Common.Gauss Common.Ladder Real RoomLocal.Proof
open scoped ENNReal

/-- The world whose matrix is zero. -/
def zeroWorld : World := .plain (fun _ _ => 0) fun _ => 0
/-- The hidden sum is a grid Gaussian of deviation `a` around 1/2, and `K = 0`. -/
def probe (a : ℝ) : Game zeroWorld where
  Known := Unit
  State := Unit
  known := pure ()
  hidden _ := (fun _ => gauss (2 ^ 10 * a) 512, fun _ => gauss (2 ^ 10 * a) 512)
  first _ _ := pure ((), 0)
  last _ _ t := pure (t 0 = 0)
def middle (a : ℝ) : (probe a).Known → Vec 5 ℝ × Vec 6 ℝ := fun _ => (fun _ => 512, fun _ => 512)
/-- The sum under the power. -/
def inside (a : ℝ) : ℝ := zeroWorld.mlwe65 ((probe a).reduction (a, a) (middle a)) + 1 / 2 ^ 376 + onUniform zeroWorld ((probe a).solver (a, a) (middle a))
/-- At the width 6 the game meets the premise with `λ = 0`, its event has a positive chance, and the right side at the order 1,116 is under 1. -/
def LiftMet : Prop := (probe 6).Near (6, 6) (middle 6) 0 ∧ 0 < (probe 6).real ∧
  K 6 1116 ^ (1 / 1116 : ℝ) * .ofReal (inside 6) ^ (1 - 1 / 1116 : ℝ) < 1
/-- Control: at the width 1/8 the game meets the premise, and the bound fails at the order 2 without the factor `K_β`. -/
def FactorNeeded : Prop := (probe (1 / 8)).Near (1 / 8, 1 / 8) (middle (1 / 8)) 0 ∧
  ENNReal.ofReal (inside (1 / 8)) ^ (1 - 1 / 2 : ℝ) < .ofReal (probe (1 / 8)).real
/-- Control: the loss at the width 6 and the order 1,116 passes 0.22 bit. -/
def LiftTight : Prop := 2 ^ (0.22 : ℝ) / 2 ^ 128 < K 6 1116 ^ (1 / 1116 : ℝ) * (1 / 2 ^ 128) ^ (1 - 1 / 1116 : ℝ)

theorem near (a : ℝ) : (probe a).Near (a, a) (middle a) 0 := fun _ => ⟨fun _ => .of_eq rfl (by simp), fun _ => .of_eq rfl (by simp)⟩
theorem law_probe (a : ℝ) (X : Hand (probe a)) : zeroWorld.env.law (form (probe a) X) True =
    mean (unif Rho) fun ρ => mean (X (ρ, 0) () 0) fun u => ind (u.2 0 = 0) := by
  rw [law_form, ← mean_ind_true]
  simp only [zeroWorld, World.plain, probe, Env.closed, Env.fixed, Ladder.lawWith_map, Ladder.lawWith_sample, mean_bind, mean_map, mean_pure,
    pmf_pure]
  exact mean_congr _ fun ρ _ => (mean_pure ..).trans (mean_congr _ fun u _ => mean_pure ..)
theorem image_zero (s : Pair) : Common.image 0 s 0 = (s.2 0 : Fq) := by simp [Common.image, Mat.app, ringMul, modq]
theorem real_eq (a : ℝ) : (probe a).real = (mean (gauss (2 ^ 10 * a) 512) fun x => ind (((x / 2 ^ 10 : ℤ) : Fq) = 0)).toReal := by
  rw [real_form, World.Pr, Env.Pr, law_probe]
  simp only [mean_map, image_zero, whole, add_zero, mean_indep₂, mean_const]
  exact congrArg _ (mean_each_coord _ 0 fun x => ind (((x / 2 ^ 10 : ℤ) : Fq) = 0))
theorem inside_le (a : ℝ) : inside a ≤ 0.112 := by
  have few (n : ℤ) : mean nine (fun x => ind (((x + n : ℤ) : Fq) = 0)) ≤ 1 / 9 := by
    rw [Ladder.nine, interval, pmf_map, mean_map]
    refine (mean_unif_set {v : Fin (8 + 1) | ((-4 + v.val + n : ℤ) : Fq) = 0} 1 (Set.encard_le_one_iff.2 fun v w hv hw => ?_)).trans_eq (by simp)
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (hv.trans hw.symm)
    rw [show ((q : ℕ) : ℤ) = 8380417 from rfl] at this
    omega
  have : zeroWorld.mlwe65 ((probe a).reduction (a, a) (middle a)) + onUniform zeroWorld ((probe a).solver (a, a) (middle a)) ≤ 1 / 9 := by
    rw [right_side, World.Pr, Env.Pr, law_probe]
    refine ENNReal.toReal_le_of_le_ofReal (by norm_num) (mean_le _ fun ρ _ => ?_)
    simp only [after, mean_bind, mean_map, conv_eq, image_zero]
    refine mean_le _ fun s _ => (mean_comm ..).trans_le (mean_le _ fun ν _ => ?_)
    simp only [key_eq, mean_indep₂, Prod.snd_add, Pi.add_apply, mean_const]
    exact ((mean_each_coord _ 0 fun x => ind (((x + ν.2 0 : ℤ) : Fq) = 0)).trans_le (few _)).trans_eq (by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp)
  have e : (1 : ℝ) / 2 ^ 376 ≤ 1 / 2 ^ 12 := one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ one_le_two (by norm_num))
  unfold inside; linarith
theorem liftMet : LiftMet := by
  refine ⟨near 6, ?_, ?_⟩
  · rw [real_eq]
    refine ENNReal.toReal_pos (fun z => (mean_ind_eq_zero ..).1 z 0 (mem_support_gauss (by norm_num) _ _) (by simp)) (mean_ind_ne_top _ _)
  have k : K 6 1116 ≤ ENNReal.ofReal (exp 0.03029) ^ 2816 := pow_le_pow_left' (iSup_le fun c => (moment_mem c).2) _
  have i : ENNReal.ofReal (inside 6) ≤ .ofReal (exp (-1)) := ENNReal.ofReal_le_ofReal ((inside_le 6).trans (by linarith [exp_neg_one_gt_d9]))
  refine (mul_le_mul' (ENNReal.rpow_le_rpow k (by norm_num)) (ENNReal.rpow_le_rpow i (by norm_num))).trans_lt ?_
  rw [← ENNReal.ofReal_pow (exp_pos _).le, ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos (exp_pos _),
    ← ENNReal.ofReal_mul (by positivity), ← exp_nat_mul, ← exp_mul, ← exp_mul, ← exp_add, ENNReal.ofReal_lt_one]
  exact exp_lt_one_iff.2 (by norm_num)
theorem factorNeeded : FactorNeeded := by
  refine ⟨near _, ?_⟩
  have t := tail_abs (s := 2 ^ 10 * (1 / 8)) (T := 512) (by norm_num) (by norm_num)
  have s := gauss_map_add (s := 2 ^ 10 * (1 / 8)) (by norm_num) 0 512
  have e : 2 * exp (-512 ^ 2 / (2 * (2 ^ 10 * (1 / 8)) ^ 2)) ≤ 1 / 2 := by
    rw [show (-512 ^ 2 / (2 * (2 ^ 10 * (1 / 8)) ^ 2) : ℝ) = -8 by norm_num, exp_neg]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 4) (show 4 ≤ exp 8 by linarith [add_one_le_exp 8]); linarith
  have big : ENNReal.ofReal (1 / 2) ≤ mean (gauss (2 ^ 10 * (1 / 8)) 512) fun x => ind (((x / 2 ^ 10 : ℤ) : Fq) = 0) := by
    rw [show (512 : ℝ) = 0 + (512 : ℤ) by norm_num, ← s, mean_map]
    have a := mean_ind_add_not (gauss (2 ^ 10 * (1 / 8)) 0) fun x => (512 : ℝ) ≤ |(x : ℝ)|
    refine le_trans ?_ (mean_ind_mono (E := fun x : ℤ => ¬ (512 : ℝ) ≤ |(x : ℝ)|) _ fun x _ h => ?_)
    · rw [ENNReal.eq_sub_of_add_eq (mean_ind_ne_top _ _) ((add_comm ..).trans a)]
      refine le_trans (le_of_eq ?_) (tsub_le_tsub_left (t.trans (ENNReal.ofReal_le_ofReal e)) 1)
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
    · have : |x| < 512 := by exact_mod_cast not_le.1 h
      rw [show (x + 512) / 2 ^ 10 = 0 by rw [abs_lt] at this; omega, Int.cast_zero]
  rw [real_eq, ENNReal.ofReal_toReal (mean_ind_ne_top _ _)]
  refine lt_of_lt_of_le (lt_of_le_of_lt (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (inside_le _)) (by norm_num)) ?_) big
  rw [ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_lt_ofReal_iff (by norm_num), show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← sqrt_eq_rpow]
  exact (sqrt_lt' (by norm_num)).2 (by norm_num)
theorem liftTight : LiftTight := by
  have k : ENNReal.ofReal (exp 0.029) ^ 2816 ≤ K 6 1116 := pow_le_pow_left' ((moment_mem 0).1.trans (le_iSup (fun c => moment 6 c 1116) 0)) _
  refine lt_of_lt_of_le ?_ ((loss_eq _).ge.trans (mul_le_mul_left (ENNReal.rpow_le_rpow k (by norm_num)) _))
  refine ENNReal.div_lt_div_right (by simp) (by simp) (ENNReal.rpow_lt_rpow_of_exponent_lt ENNReal.one_lt_two ENNReal.ofNat_ne_top ?_)
  rw [lt_div_iff₀ (by norm_num), ← sub_lt_iff_lt_add, lt_div_iff₀ (log_pos one_lt_two)]
  linarith [log_two_lt_d9]
end RoomLocal.Witness
