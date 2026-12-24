import Glaze.Centred.Game.Proof.Honest.Path
import Glaze.Centred.Proof.Check.Roots
import Glaze.Counted.Proof.Rows
import Glaze.Counted.Proof.Ripple.Release
/-! # The price of the ripple in numbers, a witness and a control -/
noncomputable section
namespace Glaze.Game.Joined.Counted
open Common hiding Vec
open Classical Real JointTest
open Finset hiding image
open scoped ENNReal

def hundredths (x : Record) : ℕ := 10 * x.printed.ε - if x.size.number = 178 then 1 else 0
/-- Bounds on `ε²` in units of `2⁻⁹⁰`. -/
def squares (x : Record) : ℚ × ℚ := let y : ℕ × ℕ := (List.lookup (hundredths x) [(3470, 1589328, 1589360), (3390, 4817941, 4818039), (2580, 362699945673, 362707199746), (3880, 5404, 5405), (2610, 239292723776, 239297509679), (2590, 315748642013, 315754957050), (2570, 416632830952, 416641163693), (2569, 422448808536, 422457257597)]).getD 0; (y.1 / 2 ^ 90, y.2 / 2 ^ 90)
theorem squares_ok : ∀ x ∈ table, let a := (squares x).1; let b := (squares x).2; 0 ≤ a ∧ a ^ 50 * 2 ^ hundredths x ≤ 1 ∧ 0 ≤ b ∧ 1 ≤ b ^ 50 * 2 ^ hundredths x ∧ b ≤ (2⁻¹ ^ 18 / 200) ^ 2 ∧ (2⁻¹ ^ 90) ^ 2 ≤ a ∧ 0.5 < 2 ^ 64 * (0.501 * 2 ^ 14 * a) ∧
    x.Qr * (2⁻¹ ^ 195 + 1.0652 * (0.501 * 2 ^ 14 * b + (if x.extra.comb = 128 then 3 else 8) * (min x.key.T x.key.m : ℕ) * 2⁻¹ ^ 77)) ≤ x.printed.Λ / 1000 + if x.size.number = 183 then 1 / 10 ^ 4 else 0 := by
  decide +kernel
theorem ε_pow (x : Record) : (x.ε ^ 2) ^ 50 * 2 ^ hundredths x = 1 := by
  rw [Record.ε, ← hundredths, ← pow_mul, ← rpow_natCast (2 ^ _ : ℝ), ← rpow_mul two_pos.le, show -(hundredths x : ℝ) / 100 * (2 * 50 : ℕ) = -(hundredths x : ℕ) by push_cast; ring, rpow_neg two_pos.le, rpow_natCast,
    inv_mul_cancel₀ (by positivity)]
theorem losses : Losses := fun x hx => by
  obtain ⟨a0, a1, b0, b1, b2, a2, a3, up⟩ := squares_ok x hx
  generalize (squares x).1 = a at *
  generalize (squares x).2 = b at *
  have e0 : 0 < x.ε := by unfold Record.ε; positivity
  have lo : (a : ℝ) ≤ x.ε ^ 2 := (pow_le_pow_iff_left₀ (by exact_mod_cast a0) (by positivity) (show 50 ≠ 0 by norm_num)).1
    (le_of_mul_le_mul_right ((show (a : ℝ) ^ 50 * 2 ^ hundredths x ≤ 1 by exact_mod_cast a1).trans_eq (ε_pow x).symm) (by positivity))
  have hi : x.ε ^ 2 ≤ b := (pow_le_pow_iff_left₀ (by positivity) (by exact_mod_cast b0) (show 50 ≠ 0 by norm_num)).1
    (le_of_mul_le_mul_right ((ε_pow x).trans_le (show (1 : ℝ) ≤ b ^ 50 * 2 ^ hundredths x by exact_mod_cast b1)) (by positivity))
  have G1 : (1 : ℝ) ≤ (1 + 1.01 * 2⁻¹ ^ 18) ^ (2 ^ 14 : ℝ) := one_le_rpow (by norm_num) (by norm_num)
  have G2 : (1 + 1.01 * 2⁻¹ ^ 18 : ℝ) ^ (2 ^ 14 : ℝ) ≤ 1.0652 := by
    refine (rpow_le_rpow (by norm_num) (by linarith [add_one_le_exp (1.01 * 2⁻¹ ^ 18 : ℝ)] : _ ≤ exp (1.01 * 2⁻¹ ^ 18)) (by norm_num)).trans ?_
    rw [← exp_mul]
    refine (exp_bound' (by norm_num) (by norm_num) (show 0 < 5 by norm_num)).trans ?_
    norm_num [sum_range_succ, Nat.factorial]
  have w0 : (0 : ℝ) ≤ (if x.extra.comb = 128 then 3 else 8) * (min x.key.T x.key.m : ℕ) * 2⁻¹ ^ 77 := by split_ifs <;> positivity
  have up := (Rat.cast_le (K := ℝ)).2 up
  have a3 := (Rat.cast_lt (K := ℝ)).2 a3
  have a2 := (Rat.cast_le (K := ℝ)).2 a2
  have b2 := (Rat.cast_le (K := ℝ)).2 b2
  simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_ofScientific, apply_ite (Rat.cast (K := ℝ)), Rat.cast_one, Rat.cast_zero] at up a3 a2 b2
  refine ⟨le_trans ?_ up, abs_le_of_sq_le_sq' (a2.trans lo) e0.le |>.2, abs_le_of_sq_le_sq' (hi.trans b2) (by positivity) |>.2, a3.trans_le ?_⟩ <;> rw [Record.price, price]
  · gcongr
  · refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (by positivity) (le_trans ?_ (le_mul_of_one_le_left (by positivity) G1))) (by positivity)
    nlinarith
theorem rippleCounts : RippleCounts := by
  have m (f : Bool → ℝ≥0∞) : mean (Common.unif Bool) f = 2⁻¹ * (f true + f false) := by simp [mean, tsum_fintype, mul_add]
  refine ⟨Common.unif Bool, fun b => if b then 1 + 2⁻¹ ^ 18 else 1 - 2⁻¹ ^ 18, fun b => by cases b <;> norm_num [abs_of_nonneg, abs_of_nonpos], ?_, ?_⟩ <;> rw [m, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    show (2⁻¹ : ℝ≥0∞) = .ofReal 2⁻¹ by simp [ENNReal.ofReal_inv_of_pos], ← ENNReal.ofReal_mul (by norm_num)]
  · norm_num
  · rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num [price]
theorem zero_passes {L : Line} (h : L ∈ Rip.Few.lines) : L.Passes 0 fun t => if t = 0 then 1000 else 0 := by
  obtain ⟨t0, t1⟩ := (Rip.Few.lineFacts h).t
  obtain ⟨b0, -⟩ := (Rip.Few.lineFacts h).B
  have s0 := (Rip.Few.lineFacts h).scale
  obtain ⟨m1, r1, n1⟩ := (by decide +kernel : ∀ L ∈ Rip.Few.lines, 28 ≤ L.m₀ ∧ L.reserve ≤ 198 ∧ 7000 ≤ L.follow.b) L h
  have m1 : (28 : ℝ) ≤ L.m₀ := by exact_mod_cast m1
  have r1 : (L.reserve : ℝ) ≤ 198 := by exact_mod_cast r1
  have n1 : (7000 : ℝ) ≤ L.b := by rw [Rip.Few.b_eq h]; exact_mod_cast n1
  have q0 : 0 < √(1 + L.t) := sqrt_pos.2 (by linarith)
  have q1 : √(1 + L.t) ≤ 1.001 := sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have s1 : L.scale ≤ 650000 := by
    rw [Line.scale, div_le_iff₀ (by have := log_pos one_lt_two; positivity)]; nlinarith [log_two_gt_d9]
  have const {a : ℝ} : Glaze.avg (fun _ => a) = a ∧ Glaze.sd (fun _ => a) = 0 := by
    have : Glaze.avg (fun _ => a) = a := by rw [Glaze.avg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    exact ⟨this, by rw [Glaze.sd, this, sub_self, Glaze.avg]; simp⟩
  refine ⟨fun t => by by_cases c : t = 0 <;> simp [c], ?_⟩
  have len : (L.checked 0 fun t => if t = 0 then 1000 else 0).len = L.B / √(1 + L.t) := rfl
  have load (j) : (L.checked 0 fun t => if t = 0 then 1000 else 0).load j = 0 := by simp [Checked.load, Line.checked, Row.checked, Glaze.value]
  have k (t) : (L.checked 0 fun t => if t = 0 then 1000 else 0).kappa t = if t = 0 then 1000 / (L.scale * √(1 + L.t)) else 0 := by
    have : ∀ t : Fin 256, selfAdjoint (fun t => if t = 0 then 1000 else 0) t = if t = 0 then 1000 else 0 := by decide +kernel
    show (selfAdjoint _ t : ℝ) / _ = _
    rw [this]; split_ifs <;> simp
  generalize L.checked 0 _ = K at len load k ⊢
  have v (j) : Glaze.value K.kappa j = (1000 / (L.scale * √(1 + L.t)) : ℝ) := by
    rw [Glaze.value, sum_eq_single_of_mem 0 (mem_univ _) fun b _ c => by rw [k, if_neg c, Complex.ofReal_zero, zero_mul], k, if_pos rfl, Fin.val_zero, pow_zero, mul_one]
  have sq (j) : K.kappaSq j = (1000 / (L.scale * √(1 + L.t))) ^ 2 := by rw [Checked.kappaSq, v, Complex.ofReal_re]
  refine ⟨fun m hm => by rw [k, k, if_neg hm, if_neg (neg_ne_zero.2 hm), neg_zero], fun j => ?_, fun j => by rw [load, zero_div, sq]; positivity, ?_, ?_⟩
  · rw [v, Complex.ofReal_re, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul s1 q1 q0.le (by norm_num)]
  · rw [funext sq, const.1, const.2, len, Line.B, div_div, mul_zero, add_zero, div_pow, div_pow, ← mul_div_assoc]
    gcongr; nlinarith
  · rw [funext load, const.1, const.2, len, mul_zero, mul_zero, add_zero, sub_nonneg]
    gcongr; linarith
theorem rippleMet : RippleMet := ⟨Path.exists_even, Prem.exists_fit, fun z hz w =>
  have h := (Rip.Few.eps_eq z hz w).1; ⟨⟨_, zero_passes h⟩, (Rip.Few.b_eq h).trans (ranges z hz).2.1⟩⟩

end Glaze.Game.Joined.Counted
