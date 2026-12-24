import Ml87.Glaze.Centred.Game.Proof.Figures.HonestGrid
import Ml87.Glaze.Centred.Game.Proof.Premises.Extra
-- A copy of `Glaze.Centred.Game.Proof.Figures.HonestWrap` at the constants of ML-DSA-87.
/-! # A pass by a wrap modulo the prime of the scores -/
noncomputable section
namespace Glaze.Game.Qty
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Prem Prem.Grid
open Finset hiding image
open scoped ENNReal

namespace Honest

theorem ind_le {p : Prop} {x : ℝ≥0∞} (h : p → 1 ≤ x) : ind p ≤ x := by
  unfold ind
  split_ifs with a
  exacts [h a, zero_le]

theorem factor_exp {s : ℝ} (hs : s ≤ 100) (y : ℝ) :
    (1 + 2⁻¹ ^ 200 : ℝ≥0∞) ^ 2 * .ofReal (exp (y + s * (unit ^ 2 / 24))) ≤ .ofReal (1.00001 * exp y) := by
  rw [factor_eq, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), exp_add, mul_comm (exp y), ← mul_assoc]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  have u : unit ^ 2 ≤ 1 / 10 ^ 10 := (pow_le_pow_left₀ unit_mem.1.le unit_mem.2 2).trans (by norm_num)
  have a : exp (s * (unit ^ 2 / 24)) ≤ 1.000001 := (exp_le_exp.2 (show _ ≤ 1 / 10 ^ 7 by nlinarith [sq_nonneg unit])).trans
    ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))
  exact (mul_le_mul (show _ ≤ (1.000001 : ℝ) by norm_num) a (exp_pos _).le (by norm_num)).trans (by norm_num)

theorem freeMass_shells_le (B : ℝ) (n : ℤ) : freeMass B shells n ≤ .ofReal 1.0001 * freeMass B (chiLaw 257) n := by
  have a : (2 : ℝ) ^ (-67.9 : ℝ) ≤ 0.0001 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (show (-67.9 : ℝ) ≤ -(14 : ℕ) by norm_num)).trans (by
      rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]; norm_num)
  rw [Extra.freeMass_eq, Extra.freeMass_eq, shells_eq, lintegral_add_measure, show (1.0001 : ℝ) = 1 + 0.0001 by norm_num,
    ENNReal.ofReal_add zero_le_one (by norm_num), ENNReal.ofReal_one, add_mul, one_mul]
  refine add_le_add (lintegral_mono' inner_le le_rfl) ((lintegral_mono' extra_le le_rfl).trans ?_)
  rw [lintegral_smul_measure, smul_eq_mul]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal a) _

/-- The moment generating function of the honest scores. -/
theorem mgf_shells (ρ : Row) {h : ℕ} (h7 : h ≤ 9) {s : ℝ} (hs : s ≤ 100) :
    mean (freeSum ρ shells h) (fun x => weigh s x.1) ≤ .ofReal (1.001 * exp (spread ρ h * (s ^ 2 - s) / 2)) := by
  have := shells_prob
  have one : ∑' n, freeMass ρ.B shells n * weigh s n ≤ .ofReal (1.0001 * (1.00001 * exp ((ρ.B ^ 2 + s2) * (s ^ 2 - s) / 2))) := by
    refine (ENNReal.tsum_le_tsum fun n => mul_le_mul_left (freeMass_shells_le ρ.B n) _).trans ?_
    simp only [mul_assoc (ENNReal.ofReal 1.0001)]
    rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (p := 1.0001) (by norm_num)]
    exact mul_le_mul_right ((mgf_chi ρ.B s).trans (factor_exp hs _)) _
  rw [mgf_freeSum]
  refine (pow_le_pow_left' one h).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity), ← mul_assoc, mul_pow, ← exp_nat_mul]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul ((pow_le_pow_right₀ (by norm_num) h7).trans (by norm_num)) (le_of_eq ?_)
    (exp_pos _).le (by norm_num))
  rw [spread]; congr 1; ring

variable {ρ : Row} {R : Rotation} {C : Finset (Party ρ)} {e : Party ρ → Option Entry} {ω : Party ρ → Twist R} {c : Chal}
theorem prime_eq : ((prime : ℕ) : ℤ) = 16476570255361 := by norm_num [prime]
/-- The cheaters add an integer between their least and their largest total. -/
theorem passes_total {v : ℤ} {p : Party ρ → Score × ℤ} (h : Passes C e ω c v p) : Provable C e ω c ∧
    ∃ a, least C e ω c ≤ a ∧ a ≤ most C e ω c ∧ ρ.start ≤ (v + a) % 16476570255361 ∧ (v + a) % 16476570255361 < ρ.start + Row.window := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun l hl => (h1 l hl).imp fun x hx => ⟨hx.1, hx.2.1⟩, ?_⟩
  have : ∀ l ∈ C, ∃ a : ℤ, min (scoreAt e ω c l lowEnd) (scoreAt e ω c l highEnd) - slack ≤ a ∧
      a ≤ max (scoreAt e ω c l lowEnd) (scoreAt e ω c l highEnd) + slack ∧ (p l).1 = a := fun l hl => by
    obtain ⟨x, hx, -, r1, r2, s, hs, es⟩ := h1 l hl
    refine ⟨s - (ρ.half + ρ.m₀ * (p l).2 * x.top ρ (ω l) c), ?_⟩
    rw [Int.cast_sub, ← es, add_sub_cancel_right]
    simp only [scoreAt, Option.mem_def.1 hx, Option.elim_some, and_true, mul_right_comm (ρ.m₀ : ℤ) _ (x.top ρ (ω l) c)]
    have a := abs_le.1 hs
    have l1 : lowEnd (x.shell (ω l)) ≤ (p l).2 := sub_nonneg.1 r1.1
    have l2 : (p l).2 ≤ highEnd (x.shell (ω l)) := sub_nonneg.1 r2.1
    rcases le_total 0 (ρ.m₀ * x.top ρ (ω l) c) with t | t
    · have := mul_le_mul_of_nonneg_left l1 t; have := mul_le_mul_of_nonneg_left l2 t
      omega
    · have := mul_le_mul_of_nonpos_left l1 t; have := mul_le_mul_of_nonpos_left l2 t
      omega
  choose! a ha using this
  have e : (v + ∑ l ∈ C, (p l).1 : Score) = ((v + ∑ l ∈ C, a l : ℤ) : Score) := by
    rw [Int.cast_add, Int.cast_sum, sum_congr rfl fun l hl => (ha l hl).2.2]
  rw [e, Row.InWindow, ZMod.val_intCast, prime_eq] at h2
  exact ⟨∑ l ∈ C, a l, sum_le_sum fun l hl => (ha l hl).1, sum_le_sum fun l hl => (ha l hl).2.1, h2⟩

theorem rows_coin : ∀ ρ ∈ rows, ρ.level ≤ 5006 ∧ ρ.chain ≤ 20 := by decide +kernel
theorem window_mem : 2081000000000 ≤ Row.window ∧ Row.window ≤ 2082000000000 := by
  obtain ⟨a, b⟩ := units_near 3.5
  obtain ⟨c, d⟩ := unit_near
  rw [Row.window]
  constructor <;> rw [← Int.cast_le (R := ℝ)] <;> refine le_of_mul_le_mul_right ?_ unit_mem.1 <;> push_cast <;> linarith
theorem start_mem (h : ρ ∈ rows) : 0 ≤ ρ.start ∧ ρ.start ≤ 3300000000000 := by
  obtain ⟨a, b⟩ := units_near (ρ.level / 1000)
  obtain ⟨c, d⟩ := unit_near
  have l : (ρ.level : ℝ) ≤ 5006 := by exact_mod_cast (rows_coin ρ h).1
  have l0 : (0 : ℝ) ≤ ρ.level := Nat.cast_nonneg _
  rw [Row.start]
  constructor
  · refine Int.le_of_lt_add_one (Int.cast_lt (R := ℝ).1 (lt_of_mul_lt_mul_right ?_ unit_mem.1.le))
    push_cast; linarith
  · rw [← Int.cast_le (R := ℝ)]; refine le_of_mul_le_mul_right ?_ unit_mem.1; push_cast; linarith

/-- A pass outside the safe case needs a far sum of the scores. -/
theorem far_of_wrap (h : ρ ∈ rows) (K : ℕ) (J : Fin 128) (n : ℤ) {p : Party ρ → Score × ℤ}
    (a : Passes C e ω c ((if K < ρ.chain then (K : ℤ) * (3 * 2 ^ 37) else ρ.far) + combIntegers.getD J 0 + n) p)
    (b : ¬ (decide (K < ρ.chain) ∧ Safe C e ω c ((if K < ρ.chain then (K : ℤ) * (3 * 2 ^ 37) else ρ.far) + combIntegers.getD J 0 + n))) :
    6782000000000 ≤ n + most C e ω c ∨ n + least C e ω c ≤ -7140000000000 := by
  obtain ⟨P, x, x1, x2, x3, x4⟩ := passes_total a
  have := comb_mem J; have := window_mem; have := start_mem h; have := (rows_coin ρ h).2
  simp only [Safe, P, true_and, decide_eq_true_eq] at b
  by_cases k : K < ρ.chain
  · simp only [if_pos k] at x3 x4 b
    omega
  · simp only [if_neg k, Row.far, prime_eq] at x3 x4
    omega

end Honest
open Honest

theorem wrapMass : WrapMass := by
  intro R ρ hρ C h e ω c s h1 h7 s0 s1
  by_cases P : Provable C e ω c
  swap
  · rw [ind_neg P, zero_mul]
    exact mean_le _ fun v _ => (ind_neg fun a => P (passes_total a.1.choose_spec).1).le
  rw [ind_pos P, one_mul, total]
  simp only [mean_bind', mean_pure']
  refine (mean_mono _ (g' := fun n => .ofReal (exp (s * (most C e ω c * unit - 11.4))) * weigh s n.1 +
    .ofReal (exp (s * (-(least C e ω c * unit) - 12))) * weigh (-s) n.1) fun n _ => ?_).trans ?_
  · rw [Row.coin]
    simp only [mean_bind', mean_pure']
    refine mean_le _ fun bits _ => mean_le _ fun J _ => ?_
    refine ind_le fun a => ?_
    obtain ⟨u1, u2⟩ := unit_near
    simp only [weigh, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    rcases far_of_wrap hρ _ J n.1 a.1.choose_spec a.2 with b | b
    · refine le_add_right (ENNReal.one_le_ofReal.2 (one_le_exp ?_))
      have b : (6782000000000 : ℝ) ≤ n.1 + most C e ω c := by exact_mod_cast b
      rw [← mul_add]
      exact mul_nonneg s0 (by nlinarith)
    · refine le_add_left (ENNReal.one_le_ofReal.2 (one_le_exp ?_))
      have b : (n.1 + least C e ω c : ℝ) ≤ -7140000000000 := by exact_mod_cast b
      rw [neg_mul s, ← mul_neg s, ← mul_add]
      exact mul_nonneg s0 (by nlinarith)
  · rw [mean_add, mean_mul, mean_mul, mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ((mul_le_mul_right (mgf_shells ρ h7 s1) _).trans_eq ?_)
      ((mul_le_mul_right (mgf_shells ρ h7 (s := -s) (by linarith)) _).trans_eq ?_) <;>
      rw [← ENNReal.ofReal_mul (exp_pos _).le, exp_add, mul_left_comm]
    rw [neg_sq, sub_neg_eq_add]

end Glaze.Game.Qty
