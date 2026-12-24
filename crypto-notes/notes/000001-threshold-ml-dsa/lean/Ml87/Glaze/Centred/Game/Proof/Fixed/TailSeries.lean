import Ml87.Glaze.Centred.Game.Proof.Fixed.TailPlace
import Ml87.Glaze.Centred.Game.Proof.Fixed.TailNormal
import Ml87.Glaze.Centred.Game.Proof.Fixed.TailLow
import Ml87.Glaze.Centred.Game.Proof.Fixed.TailHigh
import Ml87.Glaze.Centred.Game.Proof.Fixed.NormalCells
import Ml87.Glaze.Centred.Game.Proof.Fixed.RadiusLevel
-- A copy of `Glaze.Centred.Game.Proof.Fixed.TailSeries` at the constants of ML-DSA-87.
/-! # The series for normal values and for the radius are sharp -/
noncomputable section
namespace Glaze.Game.Fixed
namespace Tail
open Real Set Spec
open Pingo.Scores (tail)
open Pingo.Scores.Proof (tail_eq tail_anti chiTotal chiTotal_pos continuous_chiDensity)

/-- The program is near the inverse of the tail. -/
theorem invert_near {σ lo hi : ℤ} {rows fix : List (List ℤ)} (h : Shaped σ rows fix lo hi) (hσ : |(σ : ℝ)| = 1)
    {G φ ψ : ℝ → ℝ} {P' P'' : ℕ → ℝ → ℝ} (c : Chain G φ ψ lo hi (fun i => real (inPowers (long σ rows fix i))) P' P'')
    (cal : |ratio φ (fun i => real (inPowers (long σ rows fix i))) P' 0 (-2) - 1| ≤ 2⁻¹ ^ 88) {p : ℕ} (p1 : 2 ^ 96 ≤ p) (p2 : p ≤ 2 ^ 191)
    {z : ℝ} (hz : |G z - p / 2 ^ 192| ≤ 2⁻¹ ^ 190) : |σ * (invert rows p / 2 ^ 112) - z| ≤ 2⁻¹ ^ 81 := by
  obtain ⟨i, hi', w, hw, e, τ, hτ, program⟩ := invert_place p1 p2
  have p1 : (2 : ℝ) ^ 96 ≤ p := by exact_mod_cast p1
  rw [program]
  exact (abs_sub_le _ _ _).trans ((add_le_add (row_near h hσ hi' hw hτ)
    (c.near cal (by omega) hw (by rw [e]; linarith) (e ▸ hz))).trans (by norm_num))

/-! ## Normal values -/
theorem upper_der (x : ℝ) : HasDerivAt upper (-exp (-x ^ 2 / 2 - log √(2 * π))) x := by
  have e : upper = fun x => upper 0 - (∫ t in (0 : ℝ)..x, exp (-t ^ 2 / 2)) / √(2 * π) := funext fun x => by
    rcases le_total 0 x with c | c
    · rw [← upper_sub c, sub_sub_cancel]
    · rw [intervalIntegral.integral_symm, neg_div, ← upper_sub c]; ring
  rw [e, exp_sub, exp_log (by positivity)]
  exact (((Continuous.integral_hasStrictDerivAt (by fun_prop) 0 x).hasDerivAt).div_const _).const_sub _

set_option exponentiation.threshold 600 in
theorem normal_chain : let a (i : ℕ) := inPowers (long 1 normalTail normalFix i)
    Chain upper (fun x => -x ^ 2 / 2 - log √(2 * π)) (fun x => -x) (-1 : ℤ) (40 : ℤ) (fun i => real (a i)) (fun i => real (der (a i)))
      fun i => real (der (der (a i))) := by
  refine chain_of normal_shaped upper_anti.antitone (fun x hx => ⟨upper_der x, ?_, ?_⟩) (fun i hi w hw _ s => ?_) ⟨(upper_pos _).le, ?_⟩
  · exact (((hasDerivAt_pow 2 x).neg.div_const 2).sub_const _).congr_deriv (by simp; ring)
  · push_cast at hx
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  · have r := ev_le (normal_fits i hi) hw
    rw [ev_residual, abs_mul, abs_of_pos (by positivity)] at r
    generalize inPowers _ = a at r s ⊢
    generalize real a w = x, real (der a) w = y, real (der (der a)) w = z, (2 : ℝ) ^ i / 4 * (lnTwo / 2 ^ 140) = l at *
    have y0 : 0 < y := by linarith
    rw [show -x * y + z / y + l = (z - x * y ^ 2 + l * y) / y by field_simp; ring, abs_div, abs_of_pos y0, div_le_iff₀ y0]
    push_cast at r; linarith
  · have e : 18 ≤ real (inPowers (long 1 normalTail normalFix 7)) 2 := by
      rw [(real_int _).1, le_div_iff₀ (by positivity)]; exact_mod_cast normal_ends.2
    refine (upper_anti.antitone e).trans ((mills (by norm_num)).trans ?_)
    rw [show (-18 ^ 2 / 2 : ℝ) = -(162 : ℕ) by norm_num, div_le_iff₀ (by positivity)]
    linarith [Radius.exp_neg_le 162, root_two_pi.1]

/-! ## The radius -/
def chiLog (x : ℝ) : ℝ := 256 * log x - x ^ 2 / 2 - log (chiTotal 257)
theorem chiLog_neg (x : ℝ) : chiLog (-x) = chiLog x := by rw [chiLog, log_neg_eq_log, neg_sq, chiLog]
theorem tail_der {x : ℝ} (h : 0 < x) : HasDerivAt (tail 257) (-exp (chiLog x)) x := by
  have e : exp (chiLog x) = chiDensity 257 x / chiTotal 257 := by
    rw [chiLog, exp_sub, exp_log (chiTotal_pos (by norm_num)), sub_eq_add_neg, exp_add, show (256 : ℝ) = (256 : ℕ) from rfl, exp_nat_mul,
      exp_log h, chiDensity, neg_div]
  rw [e]
  exact (((((continuous_chiDensity 257).integral_hasStrictDerivAt 0 x).hasDerivAt).div_const _).const_sub 1).congr_of_eventuallyEq
    ((lt_mem_nhds h).mono fun y hy => tail_eq (by norm_num) hy.le)
theorem chiLog_der {x : ℝ} (a : 4 ≤ |x|) (b : |x| ≤ 41) : HasDerivAt chiLog (256 / x - x) x ∧ |256 / x - x| ≤ 128 := by
  have x0 : x ≠ 0 := abs_pos.1 (by linarith)
  refine ⟨((((hasDerivAt_log x0).const_mul 256).sub ((hasDerivAt_pow 2 x).div_const 2)).sub_const _).congr_deriv (by simp; ring),
    (abs_sub _ _).trans ?_⟩
  have : |256 / x| ≤ 64 := by rw [abs_div, div_le_iff₀ (by linarith), abs_of_pos (by norm_num)]; linarith
  linarith

set_option exponentiation.threshold 600 in
theorem radius_residual {σ : ℤ} {rows fix : List (List ℤ)} {i : ℕ} (h : RadiusFits σ rows fix i) {w : ℝ} (hw : w ∈ Icc (-2 : ℝ) 2) :
    let a := inPowers (long σ rows fix i); 5 ≤ |real a w| → 1 / 16 ≤ real (der a) w →
    |(256 / real a w - real a w) * real (der a) w + real (der (der a)) w / real (der a) w + 2 ^ i / 4 * (lnTwo / 2 ^ 140)| ≤ 2⁻¹ ^ 96 := by
  intro a m s
  have r := ev_le h hw
  have e (p : List ℤ) : ev p w = 2 ^ 125 * real p w := by rw [real, mul_div_cancel₀ _ (by positivity)]
  rw [ev_plus, ev_mul, ev_times, ev_mul, ev_residual, e, e (der _)] at r
  change |_ * real a w * (_ * (real (der (der a)) w - real a w * real (der a) w ^ 2 + _ * real (der a) w)) +
    _ * (_ * real (der a) w * (_ * real (der a) w))| ≤ _ at r
  generalize real a w = x, real (der a) w = y, real (der (der a)) w = z, (2 : ℝ) ^ i / 4 * (lnTwo / 2 ^ 140) = l at *
  have y0 : 0 < y := by linarith
  have x0 : x ≠ 0 := abs_pos.1 (by linarith)
  have p := mul_le_mul m s (by norm_num) (abs_nonneg _)
  rw [show (256 / x - x) * y + z / y + l = (x * (z - x * y ^ 2 + l * y) + 256 * y ^ 2) / (x * y) by field_simp; ring, abs_div, abs_mul x,
    abs_of_pos y0, div_le_iff₀ (by linarith), abs_le]
  rw [Int.cast_pow, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_ofNat, abs_le, show (2 : ℝ) ^ 517 = 2 ^ 400 * 2 ^ 117 by norm_num,
    show (2 : ℝ) ^ 542 = 2 ^ 400 * 2 ^ 142 by norm_num] at r
  have k : (0 : ℝ) < 2 ^ 400 := by positivity
  generalize (2 : ℝ) ^ 400 = K at *
  constructor <;> refine le_of_mul_le_mul_left ?_ k <;> linarith [r.1, r.2, mul_le_mul_of_nonneg_left p k.le]

set_option exponentiation.threshold 600 in
theorem high_chain : let a (i : ℕ) := inPowers (long 1 highTail highFix i)
    Chain (tail 257) chiLog (fun x => 256 / x - x) (5 : ℤ) (40 : ℤ) (fun i => real (a i)) (fun i => real (der (a i)))
      fun i => real (der (der (a i))) := by
  refine chain_of high_shaped (tail_anti (by norm_num)) (fun x hx => ?_)
    (fun i hi w hw m => radius_residual (high_fits i hi) hw (le_trans (by exact_mod_cast m.1) (le_abs_self _)))
    ⟨MeasureTheory.measureReal_nonneg, ?_⟩
  · push_cast at hx
    have := abs_of_pos (show 0 < x by linarith [hx.1])
    exact ⟨tail_der (by linarith [hx.1]), chiLog_der (by linarith [hx.1]) (by linarith [hx.2])⟩
  · have e : 30 ≤ real (inPowers (long 1 highTail highFix 7)) 2 := by
      rw [(real_int _).1, le_div_iff₀ (by positivity)]; exact_mod_cast radius_ends.2.2.2
    refine (tail_anti (by norm_num) e).trans (ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((Prem.chi_tail 256 (a := 1 / 2) (c := (337 : ℕ)) (by norm_num) measurableSet_Ioi fun r hr r0 => ?_).trans
        (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (Radius.exp_neg_le 337) (by positivity)).trans (by norm_num)))))
    have : 30 < r := hr
    push_cast; nlinarith

set_option exponentiation.threshold 600 in
theorem low_chain : let a (i : ℕ) := inPowers (long (-1) lowTail lowFix i)
    Chain (fun x => 1 - tail 257 (-x)) chiLog (fun x => 256 / x - x) (-40 : ℤ) (-5 : ℤ) (fun i => real (a i)) (fun i => real (der (a i)))
      fun i => real (der (der (a i))) := by
  refine chain_of low_shaped (fun x y l => sub_le_sub_left (tail_anti (by norm_num) (neg_le_neg l)) 1) (fun x hx => ?_)
    (fun i hi w hw m => radius_residual (low_fits i hi) hw (le_trans (le_neg.1 (by exact_mod_cast m.2)) (neg_le_abs _))) ?_
  · push_cast at hx
    have := abs_of_neg (show x < 0 by linarith [hx.2])
    exact ⟨(((tail_der (x := -x) (by linarith [hx.2])).comp x (hasDerivAt_neg x)).const_sub 1).congr_deriv (by rw [chiLog_neg]; ring),
      chiLog_der (by linarith [hx.2]) (by linarith [hx.1])⟩
  · have e : -6 ≤ real (inPowers (long (-1) lowTail lowFix 7)) 2 := by
      rw [(real_int _).1, le_div_iff₀ (by positivity)]; exact_mod_cast radius_ends.2.2.1
    intro x
    rw [← Prem.chi_Iic]
    refine ⟨MeasureTheory.measureReal_nonneg, ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((Prem.chi_tail 256 (a := 3) (c := -(144 : ℕ)) (by norm_num) measurableSet_Iic fun r hr r0 => ?_).trans
        (ENNReal.ofReal_le_ofReal ?_))⟩
    · have : r ≤ 6 := le_trans hr (neg_le.1 e)
      push_cast; nlinarith
    · rw [neg_neg]; exact (mul_le_mul_of_nonneg_right (Prem.exp_nat_le 144) (by positivity)).trans (by norm_num)

theorem level_eq {s : ℕ} (h : s ≤ 63) : (Spec.level s : ℝ) = levelAt s * 2 ^ 192 := by
  interval_cases s <;> norm_num [Spec.level, levelAt]

end Tail
open Tail Spec Real Set

theorem normalSeries : NormalSeries := fun x kept => by
  have l : x.val % 2 ^ 191 < 2 ^ 191 := Nat.mod_lt _ (by positivity)
  obtain ⟨q, -, e⟩ := exists_upper (t := (x.val % 2 ^ 191 + 1 : ℕ) / 2 ^ 192) (by positivity) (half_ge l)
  have zero : real (inPowers (long 1 normalTail normalFix 0)) (-2) = 0 := by rw [(real_int _).2, normal_ends.1]; simp
  have a := invert_near normal_shaped (by simp) normal_chain (ratio_near normal_chain normal_chain rfl
    (by rw [zero, upper_zero]; norm_num)) (Nat.le_succ_of_le kept) l (z := q) (by rw [e]; simp)
  have b := Latent.nearestUp_err (invert normalTail (x.val % 2 ^ 191 + 1)) (s := 32) (by norm_num)
  simp only [normalAt, Spec.normal, real_Iic, sub_le_sub_iff_left, ← e, below_eq_Ici, csInf_Ici]
  rw [abs_le] at *
  push_cast at a ⊢
  split_ifs <;> constructor <;> linarith [a.1, a.2, b.1, b.2]

theorem radiusSeries : RadiusSeries := fun s hs u => by
  obtain ⟨e1, e2, -⟩ := radius_ends
  have e1 : real (inPowers (long (-1) lowTail lowFix 0)) (-2) = -real (inPowers (long 1 highTail highFix 0)) (-2) := by
    rw [(real_int _).2, (real_int _).2, e1, Int.cast_neg, neg_div]
  have e2 : real (der (inPowers (long (-1) lowTail lowFix 0))) (-2) = real (der (inPowers (long 1 highTail highFix 0))) (-2) := by
    rw [(real_int _).2, (real_int _).2, e2]
  have low := ratio_near low_chain high_chain (by simp only [ratio, e1, e2, chiLog_neg]) (by simp only [e1, neg_neg, sub_add_cancel])
  have high := ratio_near high_chain low_chain (by simp only [ratio, e1, e2, chiLog_neg]) (by simp only [e1, neg_neg, add_sub_cancel])
  obtain ⟨l1, l2, l3, l4, l5⟩ := (show ∀ s < 63, Spec.level s ≤ Spec.level (s + 1) ∧ 2 ^ 114 ≤ Spec.level s ∧ Spec.level (s + 1) + 2 ^ 114 ≤ 2 ^ 192 ∧
    (s < 16 → Spec.level (s + 1) ≤ 2 ^ 191) ∧ (¬s < 16 → 2 ^ 191 ≤ Spec.level s) by decide +kernel) s hs
  have u1 : u.val + 1 ≤ 2 ^ 128 := u.isLt
  have g := Nat.mul_le_mul_right (Spec.level (s + 1) - Spec.level s) u1
  obtain ⟨-, r⟩ := Radius.atLevel_spec hs (v := u.val / 2 ^ 128) (by positivity)
    ((div_le_one (by positivity)).2 (by exact_mod_cast u.isLt.le))
  rw [Radius.level, Radius.gap, div_eq_iff (Prem.levelAt_pos hs).ne'] at r
  have y : ((u.val * (Spec.level (s + 1) - Spec.level s) : ℕ) : ℝ) = u.val / 2 ^ 128 * (levelAt (s + 1) - levelAt s) * 2 ^ 192 * 2 ^ 128 := by
    rw [Nat.cast_mul, Nat.cast_sub l1, level_eq hs, level_eq hs.le]; ring
  have l := level_eq hs.le
  change |(nearestUp _ 48 : ℝ) / _ - Radius.atLevel s (u.val / 2 ^ 128)| ≤ _
  rw [← r] at y
  rw [add_mul, one_mul] at g
  clear r
  generalize Radius.atLevel s _ = r at *
  generalize u.val * (Spec.level (s + 1) - Spec.level s) = m at *
  have m1 : (((m + (2 ^ 128 - 1)) / 2 ^ 128 * 2 ^ 128 : ℕ) : ℝ) ≤ (m + 2 ^ 128 : ℕ) := Nat.cast_le.2 (by omega)
  have m2 : (m : ℝ) ≤ ((m + (2 ^ 128 - 1)) / 2 ^ 128 * 2 ^ 128 : ℕ) := Nat.cast_le.2 (by omega)
  have m3 : Spec.level s + (m + (2 ^ 128 - 1)) / 2 ^ 128 ≤ Spec.level (s + 1) := by omega
  generalize (m + (2 ^ 128 - 1)) / 2 ^ 128 = n at *
  push_cast at m1 m2
  split_ifs with c
  · have a := invert_near low_shaped (by simp) low_chain low (p := Spec.level s + n) (by omega) (m3.trans (l4 c)) (z := -r)
      (by rw [neg_neg, abs_le]; push_cast; constructor <;> linarith)
    have b := Latent.nearestUp_err (invert lowTail (Spec.level s + n)) (s := 48) (by norm_num)
    rw [abs_le] at *
    push_cast at a
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  · have a := invert_near high_shaped (by simp) high_chain high (p := 2 ^ 192 - (Spec.level s + n)) (by omega)
      (by have := l5 c; omega) (z := r) (by rw [Nat.cast_sub (by omega), abs_le]; push_cast; constructor <;> linarith)
    have b := Latent.nearestUp_err (invert highTail (2 ^ 192 - (Spec.level s + n))) (s := 48) (by norm_num)
    rw [abs_le] at *
    push_cast at a
    constructor <;> linarith [a.1, a.2, b.1, b.2]

end Glaze.Game.Fixed
