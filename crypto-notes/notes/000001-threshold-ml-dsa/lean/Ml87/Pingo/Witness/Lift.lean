import Ml87.Pingo.Proof.LiftSize.Rows
import Ml87.Glaze.Common.Tools.GaussTail
/-! # The lift: a game that meets the premise, and a control

One game serves both. Its matrix is zero, so `t` is the second part of the integer part, and its event is that the values of `t` at a set `I` of places are 0. -/
set_option exponentiation.threshold 500
noncomputable section
namespace Ml87.Pingo.Lift.Witness
open Classical Common Common.Gauss Common.Ladder Finset Real Ml87.Pingo.Lift.Proof
open scoped ENNReal

/-- The world whose matrix is zero. -/
def zeroWorld : World := .plain (fun _ _ => 0) fun _ => 0
/-- The hidden sum is a grid Gaussian of the deviations `a` around 1/2, and `F = 0`. -/
def probe (a : ℝ × ℝ) (I : Finset (Fin (8 * 256))) : Game zeroWorld where
  Known := Unit
  State := Unit
  known := pure ()
  hidden _ := (fun _ => gauss (2 ^ 10 * a.1) 512, fun _ => gauss (2 ^ 10 * a.2) 512)
  first _ _ := pure ((), 0)
  last _ _ t := pure (∀ i ∈ I, t i = 0)
def middle (a : ℝ × ℝ) (I) : (probe a I).Known → Vec 7 ℝ × Vec 8 ℝ := fun _ => (fun _ => 512, fun _ => 512)
/-- The sum under the power. -/
def inside (a : ℝ × ℝ) (I : Finset (Fin (8 * 256))) : ℝ :=
  zeroWorld.mlwe87 ((probe a I).reduction a (middle a I)) + 1 / 2 ^ 380 + onUniform zeroWorld ((probe a I).solver a (middle a I))
/-- At the widths of the 61-bit key the game on all places meets the premise with `λ = 0`, its event has a positive chance, and the right side at the order 7.7 is under `2⁻¹⁸⁷`. -/
def LiftMet : Prop := let a : ℝ × ℝ := (2.7, 2.03)
  (probe a univ).Near a (middle a univ) 0 ∧ 0 < (probe a univ).real ∧ (K a 7.7).toReal ^ (1 / 7.7 : ℝ) * inside a univ ^ (1 - 1 / 7.7 : ℝ) ≤ 2 ^ (-187 : ℝ)
/-- Control: at the width 1/8 the game on one place meets the premise, and the bound fails at the order 2 without the factor `K_α`. -/
def FactorNeeded : Prop := let a : ℝ × ℝ := (1 / 8, 1 / 8)
  (probe a {0}).Near a (middle a {0}) 0 ∧ inside a {0} ^ (1 - 1 / 2 : ℝ) < (probe a {0}).real

variable (a : ℝ × ℝ) (I : Finset (Fin (8 * 256)))
theorem near : (probe a I).Near a (middle a I) 0 := fun _ => ⟨fun _ => .of_eq rfl (by simp), fun _ => .of_eq rfl (by simp)⟩
theorem law_probe (X : Hand (probe a I)) : zeroWorld.env.law (form (probe a I) X) True =
    mean (unif Rho) fun ρ => mean (X (ρ, 0) () 0) fun u => ind (∀ i ∈ I, u.2 i = 0) := by
  rw [law_form, ← mean_ind_true]
  simp only [zeroWorld, World.plain, probe, Env.closed, Env.fixed, Ladder.lawWith_map, Ladder.lawWith_sample, mean_bind, mean_map, mean_pure,
    pmf_pure]
  exact mean_congr _ fun ρ _ => (mean_pure ..).trans (mean_congr _ fun u _ => mean_pure ..)
theorem image_zero (s : Pair) (i) : Common.image 0 s i = (s.2 i : Fq) := by simp [Common.image, Mat.app, ringMul, modq]
theorem mean_all (p : PMF ℤ) (E : Fin (8 * 256) → ℤ → Prop) :
    mean (each _ fun _ => p) (fun x => ind (∀ i ∈ I, E i (x i))) = ∏ i ∈ I, mean p fun x => ind (E i x) := by
  have e (x : Fin (8 * 256) → ℤ) : ind (∀ i ∈ I, E i (x i)) = ∏ i, if i ∈ I then ind (E i (x i)) else 1 := by
    rw [prod_ite_mem, univ_inter]
    by_cases c : ∀ i ∈ I, E i (x i)
    · rw [ind_pos c, prod_eq_one fun i hi => ind_pos (c i hi)]
    · obtain ⟨i, hi, n⟩ : ∃ i ∈ I, ¬ E i (x i) := by simpa using c
      rw [ind_neg c, prod_eq_zero hi (ind_neg n)]
  simp only [e]
  rw [mean_each_prod (fun _ => p) fun i y => if i ∈ I then ind (E i y) else 1, ← univ_inter I, ← prod_ite_mem, univ_inter]
  exact prod_congr rfl fun i _ => by split_ifs; exacts [rfl, mean_const ..]
theorem real_eq : (probe a I).real = ((mean (gauss (2 ^ 10 * a.2) 512) fun x => ind (((x / 2 ^ 10 : ℤ) : Fq) = 0)) ^ #I).toReal := by
  rw [real_form, World.Pr, Env.Pr, law_probe]
  simp only [mean_map, image_zero, whole, add_zero, mean_indep₂, mean_const]
  exact congrArg _ ((mean_all I _ fun _ x => ((x / 2 ^ 10 : ℤ) : Fq) = 0).trans (prod_const _))
theorem inside_le : 0 ≤ inside a I ∧ inside a I ≤ (1 / 5) ^ #I + 1 / 2 ^ 380 := by
  have few (n : ℤ) : mean five (fun x => ind (((x + n : ℤ) : Fq) = 0)) ≤ 1 / 5 := by
    rw [Ladder.five, interval, pmf_map, mean_map]
    refine (mean_unif_set {v : Fin (4 + 1) | ((-2 + v.val + n : ℤ) : Fq) = 0} 1 (Set.encard_le_one_iff.2 fun v w hv hw => ?_)).trans_eq (by simp)
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (hv.trans hw.symm)
    rw [show ((q : ℕ) : ℤ) = 8380417 from rfl] at this
    omega
  rw [inside, add_right_comm, right_side, World.Pr, Env.Pr, law_probe]
  refine ⟨add_nonneg ENNReal.toReal_nonneg (by positivity), add_le_add_left (ENNReal.toReal_le_of_le_ofReal (by positivity) (mean_le _ fun ρ _ => ?_)) _⟩
  simp only [after, mean_bind, mean_map, conv_eq, image_zero]
  refine mean_le _ fun s _ => (mean_comm ..).trans_le (mean_le _ fun ν _ => ?_)
  simp only [key_eq, mean_indep₂, Prod.snd_add, Pi.add_apply, mean_const]
  refine (mean_all I _ fun i x => ((x + ν.2 i : ℤ) : Fq) = 0).trans_le ((prod_le_pow_card _ _ _ fun i _ => few _).trans_eq ?_)
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]; simp
theorem liftMet : LiftMet := by
  refine ⟨near _ _, ?_, ?_⟩
  · rw [real_eq, ENNReal.toReal_pow]
    exact pow_pos (ENNReal.toReal_pos (fun z => (mean_ind_eq_zero ..).1 z 0 (mem_support_gauss (by norm_num) _ _) (by simp)) (mean_ind_ne_top _ _)) _
  obtain ⟨i0, i1⟩ := inside_le (2.7, 2.03) univ
  have i : inside (2.7, 2.03) univ ≤ 2 ^ (-249 : ℝ) := by
    have e : (1 / 5 : ℝ) ^ #(univ : Finset (Fin (8 * 256))) ≤ (1 / 2) ^ 250 := by
      rw [card_univ, Fintype.card_fin]
      exact (pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num))
    have e' : (1 : ℝ) / 2 ^ 380 ≤ 1 / 2 ^ 250 := one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ one_le_two (by norm_num))
    rw [show (-249 : ℝ) = -(249 : ℕ) by norm_num, rpow_neg zero_le_two, rpow_natCast]
    exact i1.trans ((add_le_add e e').trans (by norm_num))
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow i0 i (by norm_num)) (by positivity)).trans (Size.keys.1.2.trans ?_)
  exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
theorem factorNeeded : FactorNeeded := by
  refine ⟨near _ _, ?_⟩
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
  obtain ⟨i0, i1⟩ := inside_le (1 / 8, 1 / 8) {0}
  have e' : (1 : ℝ) / 2 ^ 380 ≤ 1 / 2 ^ 12 := one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ one_le_two (by norm_num))
  rw [card_singleton, pow_one] at i1
  rw [real_eq, card_singleton, pow_one, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← sqrt_eq_rpow]
  exact ((sqrt_lt' (by norm_num)).2 (by linarith)).trans_le ((ENNReal.ofReal_le_iff_le_toReal (mean_ind_ne_top _ _)).1 big)
end Ml87.Pingo.Lift.Witness
