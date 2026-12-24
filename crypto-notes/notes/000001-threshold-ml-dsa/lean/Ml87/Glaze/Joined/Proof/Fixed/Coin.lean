import Ml87.Glaze.Centred.Game.Proof.Fixed.TailSeries
import Ml87.Glaze.Centred.Game.Proof.Fixed.KeepSeries
import Ml87.Glaze.Centred.Game.Proof.Fixed.ScoreProgram
import Ml87.Glaze.Joined.Statement.Fixed
-- A copy of `Glaze.Joined.Proof.Fixed.Coin` at the constants of ML-DSA-87.
/-! # The programs of a trial meet their table -/
noncomputable section
namespace Glaze.Game.Joined.Fix
open Common hiding Vec
open Common.Gauss Classical JointTest Real Finset Fixed.Latent
open Fixed.Score (log_two_mem mul_le')
open Pingo.Scores.Twist (root_err)
open scoped ENNReal


theorem ms_err (a b : ℤ) {s : ℕ} (hs : 1 ≤ s) : |(ms a b s : ℝ) - a * b / 2 ^ s| ≤ 1 / 2 := by
  have := nearest_err (a * b) hs
  rwa [Int.cast_mul] at this

/-! ## The power -/
theorem fold_near {t : ℤ} {θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ 0.7) (ht : |t - 2 ^ 120 * θ| ≤ 0.52) (l : List ℕ) (hl : ∀ i ∈ l, i < 28) {a : ℤ} {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) (h : |a - 2 ^ 120 * r| ≤ 10) :
    |(l.foldl (fun a (i : ℕ) => 2 ^ 120 - ms (ms t a 120) (2 ^ 120 / (28 - i)) 120) a : ℤ) - 2 ^ 120 * l.foldl (fun r (i : ℕ) => 1 - θ * r / (28 - i)) r| ≤ 10 := by
  induction l generalizing a r with
  | nil => exact h
  | cons i l ih =>
    have lt := hl i List.mem_cons_self
    have n1 : (1 : ℝ) ≤ 28 - i := by have : (i : ℝ) + 1 ≤ 28 := by exact_mod_cast lt
                                     linarith
    have q0 : 0 ≤ θ * r / (28 - i) := by positivity
    have q1 : θ * r / (28 - i) ≤ 0.7 := (div_le_self (by positivity) n1).trans ((mul_le_of_le_one_right θ0 r1).trans θ1)
    refine ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) (by linarith) (by linarith) ?_
    have e₁ := abs_le.1 (ms_err t a (s := 120) (by norm_num))
    have e₂ := abs_le.1 (ms_err (ms t a 120) (2 ^ 120 / (28 - i)) (s := 120) (by norm_num))
    have p : (0 : ℤ) < 28 - i := by omega
    have w₁ := (Int.cast_le (R := ℝ)).2 (Int.ediv_mul_le (2 ^ 120) p.ne')
    have w₂ := (Int.cast_lt (R := ℝ)).2 (Int.lt_ediv_add_one_mul_self (2 ^ 120) p)
    beta_reduce
    generalize (2 ^ 120 / (28 - i) : ℤ) = w at *
    generalize ms (ms t a 120) w 120 = v at *
    generalize ms t a 120 = u at *
    push_cast at w₁ w₂ ⊢
    generalize (28 - i : ℝ) = n at *
    have big : |(a : ℝ)| ≤ 1.01 * 2 ^ 120 := abs_le.2 ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩
    have m₁ := abs_le.1 (mul_le' ht big)
    have m₂ := abs_le.1 (mul_le' (show |θ| ≤ 0.7 from abs_le.2 ⟨by linarith, θ1⟩) h)
    have d : |u - 2 ^ 120 * (θ * r)| ≤ 8.1 := abs_le.2 ⟨by linarith [m₁.1, m₂.1, e₁.1], by linarith [m₁.2, m₂.2, e₁.2]⟩
    have θr : 0 ≤ θ * r ∧ θ * r ≤ 0.7 := ⟨by positivity, (mul_le_of_le_one_right θ0 r1).trans θ1⟩
    have u₁ : |(u : ℝ)| ≤ 0.71 * 2 ^ 120 := abs_le.2 ⟨by linarith [(abs_le.1 d).1], by linarith [(abs_le.1 d).2]⟩
    have w₃ : |w - 2 ^ 120 / n| ≤ 1 := abs_le.2 ⟨by have := (div_lt_iff₀ (by linarith)).2 w₂; linarith, by have := (le_div_iff₀ (by linarith)).2 w₁; linarith⟩
    have m₃ := abs_le.1 (mul_le' u₁ w₃)
    have m₄ := abs_le.1 (mul_le' d (show |1 / n| ≤ 1 by rw [abs_of_pos (by positivity)]; exact div_le_one_of_le₀ n1 (by linarith)))
    simp only [div_eq_mul_inv, one_mul] at *
    exact abs_le.2 ⟨by linarith [m₃.2, m₄.2, e₂.2], by linarith [m₃.1, m₄.1, e₂.1]⟩
theorem power_near {f : ℤ} (f0 : 0 ≤ f) (f1 : f < 2 ^ 100) :
    2 ^ 120 * exp (-(log 2 * (f / 2 ^ 100))) ≤ Trier.power f ∧ (Trier.power f : ℝ) ≤ 2 ^ 120 * exp (-(log 2 * (f / 2 ^ 100))) + 2 ^ 11 := by
  obtain ⟨l₁, l₂⟩ := log_two_mem
  replace f0 : (0 : ℝ) ≤ f := by exact_mod_cast f0
  replace f1 : (f : ℝ) ≤ 2 ^ 100 := by exact_mod_cast f1.le
  set θ := log 2 * (f / 2 ^ 100)
  have θ0 : 0 ≤ θ := mul_nonneg (by linarith) (by positivity)
  have θ1 : θ ≤ 0.7 := (mul_le_mul (show log 2 ≤ 0.7 by linarith) (div_le_one_of_le₀ f1 (by positivity)) (by positivity) (by norm_num)).trans (by norm_num)
  have e := abs_le.1 (ms_err (f * 2 ^ 20) 58966440806378323534486035691038621099 (s := 126) (by norm_num))
  have m := abs_le.1 (mul_le' (show |(f : ℝ)| ≤ 2 ^ 100 from abs_le.2 ⟨by linarith, f1⟩)
    (show |58966440806378323534486035691038621099 - 2 ^ 126 * log 2| ≤ 1 from abs_le.2 ⟨by linarith, by linarith⟩))
  push_cast at e
  have a := abs_le.1 (fold_near (t := ms (f * 2 ^ 20) 58966440806378323534486035691038621099 126) θ0 θ1 (abs_le.2 ⟨by simp only [θ]; linarith [e.1, m.1], by simp only [θ]; linarith [e.2, m.2]⟩)
    (List.range 28) (fun i hi => List.mem_range.1 hi) (a := 2 ^ 120) zero_le_one le_rfl (by norm_num))
  have s : (List.range 28).foldl (fun r (i : ℕ) => 1 - θ * r / (28 - i)) 1 = ∑ k ∈ range 29, (-θ) ^ k / k.factorial := by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_append, List.foldl_cons, List.foldl_nil, sum_range_succ, range_zero, sum_empty, Nat.factorial]
    push_cast; ring
  have b := exp_bound (x := -θ) (by rw [abs_neg, abs_of_nonneg θ0]; linarith) (n := 29) (by norm_num)
  rw [abs_neg, abs_of_nonneg θ0, ← s] at b
  replace b := abs_le.1 (b.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ θ0 θ1 29) (by positivity)).trans (show _ ≤ 6 / 2 ^ 120 by norm_num [Nat.factorial])))
  rw [Trier.power, Int.cast_add]
  push_cast
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-! ## The exponent -/
theorem log_mem : |3423214029581706102431583160434 * log 2 - 2 ^ 100 * log 6.5| ≤ 0.7 := by
  have z := abs_log_sub_add_sum_range_le (x := 3 / 16) (by norm_num [abs_of_pos]) 50
  have q : |∑ i ∈ range 50, (3 / 16 : ℚ) ^ (i + 1) / (i + 1) - 276000056690238991756174753805638554 / 2 ^ 120| ≤ 1 / 2 ^ 120 := by decide +kernel
  have s := (Rat.cast_le (K := ℝ)).2 q
  push_cast at s
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 16)] at z
  have e : log 6.5 = 3 * log 2 + log (1 - 3 / 16) := by
    rw [show (6.5 : ℝ) = 2 ^ 3 * (1 - 3 / 16) by norm_num, log_mul (by norm_num) (by norm_num), log_pow]; norm_num
  replace z := abs_le.1 (z.trans (show _ ≤ 1 / 2 ^ 120 by norm_num))
  rw [e, abs_le] at *
  constructor <;> linarith [log_two_mem.1, log_two_mem.2, z.1, z.2, s.1, s.2]
theorem exponent_near {g : ℤ} (hg : g ≤ 2 ^ 53) : let x := max (g / (2 * 7873920 ^ 2) + log 6.5) 0; let e := Trier.exponent g
    0 ≤ e ∧ e < 128 * 2 ^ 100 ∧ log 2 * (e / 2 ^ 100) ≤ x ∧ x ≤ log 2 * (e / 2 ^ 100) + 0.7 * 2⁻¹ ^ 95 := by
  intro x e
  obtain ⟨l₁, l₂⟩ := log_two_mem
  have c := abs_le.1 log_mem
  have m := abs_le.1 (ms_err (g * 2 ^ 14) 16605880064005514135954460904090 (s := 64) (by norm_num))
  have a : |16605880064005514135954460904090 * log 2 - 2 ^ 150 / (2 * 7873920 ^ 2)| ≤ 0.7 := abs_le.2 ⟨by linarith, by linarith⟩
  have he : (e : ℝ) = max (ms (g * 2 ^ 14) 16605880064005514135954460904090 64 + 3423214029581706102431583160434 - 16 : ℝ) 0 := by simp only [e, Trier.exponent]; push_cast; rfl
  generalize ms (g * 2 ^ 14) 16605880064005514135954460904090 64 = u at *
  push_cast at m
  replace hg : (g : ℝ) ≤ 2 ^ 53 := by exact_mod_cast hg
  have top : (e : ℝ) < 128 * 2 ^ 100 := by rw [he]; exact max_lt (by linarith [m.2]) (by positivity)
  refine ⟨le_max_right .., by exact_mod_cast top, ?_⟩
  rw [he]
  by_cases low : (g : ℝ) < -2 ^ 49
  · have x0 : x = 0 := max_eq_right (by linarith [c.1])
    rw [x0, max_eq_right (by linarith [m.2])]; norm_num
  have p := abs_le.1 (mul_le' (show |(g : ℝ)| ≤ 2 ^ 53 from abs_le.2 ⟨by linarith, hg⟩) a)
  have q := abs_le.1 (mul_le' (abs_le.2 m) (show |log 2| ≤ 0.7 from abs_le.2 ⟨by linarith, by linarith⟩))
  rw [← max_div_div_right (by positivity), mul_max_of_nonneg _ _ (by linarith), zero_div, mul_zero]
  exact ⟨max_le_max (by linarith [p.2, q.2, c.2]) le_rfl, max_le ((show _ ≤ log 2 * ((u + 3423214029581706102431583160434 - 16) / 2 ^ 100) + 0.7 * 2⁻¹ ^ 95 by linarith [p.1, q.1, c.1]).trans (add_le_add_left (le_max_left ..) _))
    (add_nonneg (le_max_right ..) (by positivity))⟩

/-! ## The coin -/
theorem coin_true {e : ℤ} (e0 : 0 ≤ e) (e1 : e < 128 * 2 ^ 100) :
    exp (-(log 2 * (e / 2 ^ 100))) ≤ (Trier.coin e true).toReal ∧ (Trier.coin e true).toReal ≤ (1 + 2⁻¹ ^ 108) * exp (-(log 2 * (e / 2 ^ 100))) := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.ediv_nonneg e0 (show (0 : ℤ) ≤ 2 ^ 100 by positivity))
  have k1 : k < 128 := by have := (Int.ediv_lt_iff_lt_mul (show (0 : ℤ) < 2 ^ 100 by positivity)).2 e1; omega
  have f0 := Int.emod_nonneg e (show (2 ^ 100 : ℤ) ≠ 0 by positivity)
  have f1 := Int.emod_lt_of_pos e (show (0 : ℤ) < 2 ^ 100 by positivity)
  obtain ⟨p₁, p₂⟩ := power_near f0 f1
  have split : (e : ℝ) = k * 2 ^ 100 + (e % 2 ^ 100 : ℤ) := by have := Int.mul_ediv_add_emod e (2 ^ 100); rw [hk] at this; exact_mod_cast (by linarith : e = k * 2 ^ 100 + e % 2 ^ 100)
  replace f0 : (0 : ℝ) ≤ (e % 2 ^ 100 : ℤ) := by exact_mod_cast f0
  replace f1 : ((e % 2 ^ 100 : ℤ) : ℝ) ≤ 2 ^ 100 := by exact_mod_cast f1.le
  have l := log_two_mem.1
  have θ0 : 0 ≤ log 2 * ((e % 2 ^ 100 : ℤ) / 2 ^ 100) := mul_nonneg (by linarith) (by positivity)
  have y₁ : exp (-(log 2 * ((e % 2 ^ 100 : ℤ) / 2 ^ 100))) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have y₂ : 2⁻¹ ≤ exp (-(log 2 * ((e % 2 ^ 100 : ℤ) / 2 ^ 100))) := by
    rw [← exp_log (show (0 : ℝ) < 2⁻¹ by norm_num), log_inv]
    exact exp_le_exp.2 (neg_le_neg (mul_le_of_le_one_right (by linarith) (div_le_one_of_le₀ f1 (by positivity))))
  have whole : exp (-(log 2 * (e / 2 ^ 100))) = 2⁻¹ ^ k * exp (-(log 2 * ((e % 2 ^ 100 : ℤ) / 2 ^ 100))) := by
    rw [← exp_log (show (0 : ℝ) < 2⁻¹ by norm_num), log_inv, ← exp_nat_mul, ← exp_add]
    nth_rewrite 1 [split]
    congr 1; ring
  obtain ⟨P, hP⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ Trier.power (e % 2 ^ 100) by exact_mod_cast (le_trans (by positivity) p₁ : (0 : ℝ) ≤ _))
  have count (p : ℕ → Prop) [DecidablePred p] : mean (Common.unif (Word 128)) (fun u => ind (p u.val)) = #{u ∈ range (2 ^ 128) | p u} / 2 ^ 128 := by
    rw [mean, tsum_fintype]
    simp only [unif_apply, Fintype.card_fin, ind, mul_ite, mul_one, mul_zero]
    rw [Fin.sum_univ_eq_sum_range fun u => if p u then ((2 ^ 128 : ℕ) : ℝ≥0∞)⁻¹ else 0, ← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [Nat.cast_pow, Nat.cast_ofNat]
  have c₁ : #{u ∈ range (2 ^ 128) | u % 2 ^ k = 0} = 2 ^ (128 - k) := by
    have := Nat.count_modEq_card (2 ^ 128) (Nat.two_pow_pos k) 0
    rw [Nat.count_eq_card_filter_range, Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 k1.le), if_neg (Nat.not_lt_zero _), add_zero, Nat.pow_div k1.le two_pos] at this
    exact (congrArg card (filter_congr fun u _ => by simp [Nat.ModEq])).trans this
  have c₂ : #{v ∈ range (2 ^ 128) | v / 2 ^ 8 < P} = min (2 ^ 128) (P * 2 ^ 8) := by
    rw [← card_range (min _ _), ← range_inter_range]
    exact congrArg card (ext fun v => by simp only [mem_filter, mem_inter, mem_range, Nat.div_lt_iff_lt_mul (show 0 < 2 ^ 8 by norm_num)])
  have law : (Trier.coin e true).toReal = 2⁻¹ ^ k * min 1 (P / 2 ^ 120 : ℝ) := by
    have two {β : Type} {l : PMF β} (p q : β → Prop) {r : β → β → Prop} {d : ∀ u v, Decidable (r u v)} (h : ∀ u v, r u v = (p u ∧ q v)) :
        (l >>= fun u => l >>= fun v => pure (decide (r u v))) true = mean l (fun u => ind (p u)) * mean l fun v => ind (q v) := by
      rw [← mean_ind_eq]
      simp only [mean_bind', mean_pure', decide_eq_true_eq]
      simp only [h, ind_and, mean_mul, mean_mul_const]
    have e₀ : (fun u v : Word 128 => u.val % 2 ^ min (e / 2 ^ 100).toNat 128 = 0 ∧ ((v.val / 2 ^ 8 : ℕ) : ℤ) < Trier.power (e % 2 ^ 100)) = fun u v => u.val % 2 ^ k = 0 ∧ v.val / 2 ^ 8 < P := by
      rw [hk, hP, Int.toNat_natCast, min_eq_left k1.le]; simp only [Nat.cast_lt]
    have e₁ : Trier.coin e true = (2 ^ (128 - k) : ℕ) / 2 ^ 128 * ((min (2 ^ 128) (P * 2 ^ 8) : ℕ) / 2 ^ 128) :=
      (two _ _ fun u v => congrFun₂ e₀ u v).trans (congrArg₂ (· * ·) ((count (· % 2 ^ k = 0)).trans (by rw [← c₁]))
        ((count (· / 2 ^ 8 < P)).trans (by rw [← c₂])))
    rw [e₁, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_div]
    simp only [ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    rw [Nat.cast_min, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← min_div_div_right (by positivity), pow_sub₀ _ two_ne_zero k1.le, inv_pow,
      div_self (by positivity), mul_div_cancel_left₀ _ (by positivity), show (P : ℝ) * 2 ^ 8 / 2 ^ 128 = P / 2 ^ 120 by ring]
  rw [hP, Int.cast_natCast] at p₁ p₂
  rw [law, whole, mul_left_comm]
  exact ⟨mul_le_mul_of_nonneg_left (le_min y₁ (by linarith)) (by positivity), mul_le_mul_of_nonneg_left ((min_le_right ..).trans (by linarith)) (by positivity)⟩
theorem testMeets : TestMeets := by
  refine ⟨fun x hx => ⟨?_, Fixed.keepSeries _⟩, fun y z b => ?_⟩
  · obtain ⟨w0, w1, w2⟩ := root_err ((7873920 ^ 2 - 256) * 2 ^ 192)
    rw [max_eq_left (by norm_num)] at w1 w2
    have a := Fixed.normalSeries x hx
    have b := abs_le.1 (normalAt_le hx)
    have c := abs_le.1 (ms_err (((7873920 ^ 2 - 256) * 2 ^ 192 : ℤ).sqrt) (Spec.normal x) (s := 112) (by norm_num))
    simp only [Trier.printed]
    generalize ms _ (Spec.normal x) 112 = u at *
    generalize ((7873920 ^ 2 - 256) * 2 ^ 192 : ℤ).sqrt = N at *
    have e := sq_sqrt (show (0 : ℝ) ≤ 7873920 ^ 2 - 16 ^ 2 by norm_num)
    have s0 := sqrt_nonneg (7873920 ^ 2 - 16 ^ 2 : ℝ)
    have s1 : √(7873920 ^ 2 - 16 ^ 2 : ℝ) ≤ 7873920 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    generalize √(7873920 ^ 2 - 16 ^ 2 : ℝ) = s at *
    have N0 : (0 : ℝ) ≤ N := by exact_mod_cast w0
    replace w1 := (Int.cast_le (R := ℝ)).2 w1
    replace w2 := (Int.cast_lt (R := ℝ)).2 w2
    push_cast at w1 w2
    have u1 : (N : ℝ) ≤ s * 2 ^ 96 := (abs_le_of_sq_le_sq' (by rw [mul_pow, e]; linarith) (by positivity)).2
    have u2 : s * 2 ^ 96 ≤ (N : ℝ) + 1 := (abs_le_of_sq_le_sq' (by rw [mul_pow, e]; linarith) (by positivity)).2
    have m₁ := abs_le.1 (mul_le' (show |N - s * 2 ^ 96| ≤ 1 from abs_le.2 ⟨by linarith, by linarith⟩)
      (show |(Spec.normal x : ℝ) / 2 ^ 80| ≤ 13 from abs_le.2 ⟨by linarith [(abs_le.1 a).1], by linarith [(abs_le.1 a).2]⟩))
    have m₂ := abs_le.1 (mul_le' (show |s| ≤ 7873920 from abs_le.2 ⟨by linarith, s1⟩) a)
    exact abs_le.2 ⟨by linarith [m₁.1, m₂.1, c.1], by linarith [m₁.2, m₂.2, c.2]⟩
  have up (q : ℝ≥0∞) : q ≤ .ofReal (1 + 2⁻¹ ^ 94) * q := le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (by norm_num))
  have gate (p : PMF Bool) : PMF.map (fun b : Prop => decide (b ∧ Within z)) (p >>= fun a => pure (a = true)) = if Within z then p else .pure false := by
    refine ((PMF.map_bind ..).trans (congrArg p.bind (funext fun a => PMF.pure_map ..))).trans ?_
    split_ifs with w <;> simp [w]
  refine (congrFun (congrArg DFunLike.coe (gate _)) b).trans_le (le_trans ?_ (mul_le_mul_right (congrFun (congrArg DFunLike.coe (gate _)) b).ge _))
  split_ifs with w
  swap; · exact up _
  obtain ⟨e0, e1, e2, e3⟩ := exponent_near (g := ∑ j, z j ^ 2 - ∑ j, y j ^ 2) ((sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)).trans (w.1.trans (by norm_num)))
  obtain ⟨c₁, c₂⟩ := coin_true e0 e1
  generalize Trier.coin _ = q at *
  generalize log 2 * ((Trier.exponent _ : ℝ) / 2 ^ 100) = θ at *
  have exact : min 1 (exp ((∑ j, (y j : ℝ) ^ 2 - ∑ j, (z j : ℝ) ^ 2) / (2 * 7873920 ^ 2)) / 6.5) =
      exp (-max (((∑ j, z j ^ 2 - ∑ j, y j ^ 2 : ℤ) : ℝ) / (2 * 7873920 ^ 2) + log 6.5) 0) := by
    rw [neg_sup, exp_monotone.map_inf, neg_zero, exp_zero, min_comm, neg_add, exp_add, exp_neg (log _), exp_log (by norm_num), div_eq_mul_inv (exp _)]
    push_cast
    congr 3; ring
  rw [exact]
  generalize max _ (0 : ℝ) = x at *
  have x1 : exp (-x) ≤ exp (-θ) := exp_le_exp.2 (by linarith)
  have le1 : exp (-x) ≤ 1 := x1.trans (c₁.trans (ENNReal.toReal_le_of_le_ofReal zero_le_one ((q.coe_le_one _).trans_eq ENNReal.ofReal_one.symm)))
  have val (b) : biased (.ofReal (exp (-x))) b = .ofReal (if b then exp (-x) else 1 - exp (-x)) := by
    rw [← mean_ind_eq, mean_biased, min_eq_left (ENNReal.ofReal_le_one.2 le1)]
    cases b <;> simp [ind, ENNReal.ofReal_sub _ (exp_pos _).le]
  rw [val]
  cases b
  · refine le_trans ?_ (up _)
    have := q.tsum_coe
    rw [tsum_bool] at this
    rw [if_neg nofun, ENNReal.ofReal_sub _ (exp_pos _).le, ENNReal.ofReal_one, ← this]
    exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top (add_le_add_right (ENNReal.ofReal_le_of_le_toReal (x1.trans c₁)) _)
  · rw [if_pos rfl, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal (q.apply_ne_top true)]
    refine ENNReal.ofReal_le_ofReal (c₂.trans ?_)
    have : exp (-θ) ≤ exp (0.7 * 2⁻¹ ^ 95) * exp (-x) := by rw [← exp_add]; exact exp_le_exp.2 (by linarith)
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (exp_bound_div_one_sub_of_interval (by positivity) (by norm_num)) (by positivity)).trans (by norm_num)) (exp_pos _).le

end Glaze.Game.Joined.Fix
