import LateApproval.Statement.Quantum
import LateApproval.Proof.Figures
import MoulinTables.Proof.Keys.Bound

/-! # The bound for quantum adversaries, and its numbers -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Function Classical
open MoulinTables (Setup)
open MoulinCores (bits smoothFactor lifted)
open MoulinCores.Join

theorem advantage_nonneg (s : Setup) (m A) : 0 ≤ advantage s m A := ENNReal.toReal_nonneg
theorem quantumBound (h₀ : AnyGains) : QuantumBound := by
  intro s ν F q d h m ok caps sends n e
  have := h₀ s ν (F.shadow ()) (Gains.quantum q d h) m (advantage s m (F.shadow ()) + bits 300 +
    (2 * √(2 * (d + h) * (q + h)) + n) ^ 2 * (q + h + n) * bits 512 + bits 512) ok
    ((Hop.meets _ _ _ _ _).2 F q d h caps) sends (Real.sqrt_nonneg _) (le_of_eq (by
      simp only [Gains.quantum, n]
      norm_num
      ring))
  convert this using 2 <;> simp only [Gains.quantum, e, n] <;> push_cast <;> ring_nf

/-- The factor at the cap, with room for the outer root. -/
theorem factor_room {s : Setup} (ok : s.Ok) : (1 + 1 / 2 ^ 20) * s.factor ≤ 2 ^ (extra s.row - 1.28) := by
  cases s with
  | two p C C' Q =>
    refine (MoulinTables.Keys.factor_room ok).trans_eq (congrArg _ ?_)
    have := ok.1.sizes.2.1.1
    simp only [Setup.extra, Setup.row]
    generalize p.row = r at this
    cases r <;> first | exact absurd rfl this | norm_num [extra]
  | three p C C' Q => exact (MoulinTables.Keys.factor_room ok).trans_eq (by norm_num [Setup.extra, Setup.row, extra])
/-- The hidden verdict, with room for the inner root. -/
theorem rest_room (r : MoulinTables.Row) : (1 + 1 / 2 ^ 20) / (1 - most r) ≤ 2 ^ (1.28 : ℝ) := by
  have b : bits 0.28 ≤ 0.824 := bits_le 7 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : bits 1.28 = bits 0.28 / 2 ^ (1 : ℕ) := by rw [show (1.28 : ℝ) = 0.28 + (1 : ℕ) by norm_num, bits_add]
  have p := bits_pos 1.28
  have i : (2 : ℝ) ^ (1.28 : ℝ) = 1 / bits 1.28 := by rw [bits, Real.rpow_neg two_pos.le, one_div, inv_inv]
  rw [i, div_le_div_iff₀ (rest_pos r) p]
  have := most_le r
  rw [e]; norm_num at *; linarith

/-- The terms for oracles under the power. -/
theorem terms_le {q d h n W m : ℝ} (q0 : 0 ≤ q) (d0 : 0 ≤ d) (h0 : 0 ≤ h) (m0 : 0 ≤ m) (n1 : 2 ^ 22 * (m + 1) ≤ n) (hq : q ≤ W) (hd : d ≤ W) (hh : h ≤ W)
    (hn : n ≤ W) : (2 * √(2 * (d + h) * (q + h)) + n) ^ 2 * (q + h + n) * bits 512 + bits 512 +
      (2 ^ 20 + 1) * ((q + h + n) * (512 * m + 16) * bits 500) + 2 ^ 12 * (32 * m + 1) ^ 2 * bits 500 ≤ W ^ 3 * bits 504 := by
  have W1 : 2 ^ 22 ≤ W := by linarith
  have r : √(2 * (d + h) * (q + h)) ≤ 3 * W := Real.sqrt_le_iff.2 ⟨by linarith, by
    nlinarith [mul_le_mul (add_le_add hd hh) (add_le_add hq hh) (by linarith) (by linarith : 0 ≤ W + W)]⟩
  have a : (2 * √(2 * (d + h) * (q + h)) + n) ^ 2 * (q + h + n) ≤ (7 * W) ^ 2 * (3 * W) := by
    have := Real.sqrt_nonneg (2 * (d + h) * (q + h))
    gcongr <;> linarith
  have t : 2 ^ 44 * (W * (m + 1)) ≤ W ^ 3 :=
    calc _ = W * (2 ^ 22 * (m + 1)) * 2 ^ 22 := by ring
      _ ≤ W * W * W := by gcongr; linarith
      _ = _ := by ring
  have c : (q + h + n) * (512 * m + 16) ≤ 3 * W * (512 * (m + 1)) := by gcongr <;> linarith
  have u : (32 * m + 1) ^ 2 ≤ 2 ^ 10 * (W * (m + 1)) :=
    calc _ ≤ (32 * (m + 1)) ^ 2 := by gcongr; linarith
      _ = 2 ^ 10 * ((m + 1) * (m + 1)) := by ring
      _ ≤ _ := by gcongr; linarith
  have one : 1 ≤ W * (m + 1) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have b := bits_pos 512
  have e1 : bits 504 = 2 ^ 8 * bits 512 := by rw [show (512 : ℝ) = 504 + (8 : ℕ) by norm_num, bits_add]; ring
  have e2 : bits 500 = 2 ^ 12 * bits 512 := by rw [show (512 : ℝ) = 500 + (12 : ℕ) by norm_num, bits_add]; ring
  rw [e1, e2]
  calc _ = ((2 * √(2 * (d + h) * (q + h)) + n) ^ 2 * (q + h + n) + 1 + (2 ^ 20 + 1) * 2 ^ 12 * ((q + h + n) * (512 * m + 16)) +
        2 ^ 24 * (32 * m + 1) ^ 2) * bits 512 := by ring
    _ ≤ (W ^ 3 * 2 ^ 8) * bits 512 := mul_le_mul_of_nonneg_right (by linarith) b.le
    _ = _ := by ring

set_option maxHeartbeats 400000 in
/-- The bound under one count `W`. -/
theorem boundAt_le {s : Setup} (ok : s.Ok) {m W : ℕ} {q d h n x : ℝ} (a : ℝ) (q0 : 0 ≤ q) (d0 : 0 ≤ d) (h0 : 0 ≤ h) (n1 : 2 ^ 22 * (m + 1) ≤ n)
    (hq : q ≤ W) (hd : d ≤ W) (hh : h ≤ W) (hn : n ≤ W) (adv : 0 ≤ x) :
    boundAt s m (x + bits 300 + (2 * √(2 * (d + h) * (q + h)) + n) ^ 2 * (q + h + n) * bits 512 + bits 512)
      √((q + h + n) * (512 * m + 16) * bits 500) ((q + h + n) * (512 * m + 16) * bits 500) ≤ numbersAt s W m a x := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have t := terms_le q0 d0 h0 hm n1 hq hd hh hn
  have f := factor_room ok
  have W1 : (2 : ℝ) ^ 18 ≤ W := by linarith
  have n0 : 0 ≤ n := by linarith
  have b512 := bits_pos 512; have b500 := bits_pos 500; have b504 := bits_pos 504; have b160 := bits_pos s.row.farBits; have b333 := bits_pos 333
  have b300 := bits_pos 300; have b468 := bits_pos 468; have r0 := rest_pos s.row
  have up (x y : ℝ) (n : ℕ) (e : y = x + n) : bits x = 2 ^ n * bits y := by rw [e, bits_add]; field_simp
  have f0 : 0 ≤ s.factor := by have := one_le_smoothFactor; simp only [Setup.factor]; positivity
  have c0 : 0 ≤ (2 * √(2 * (d + h) * (q + h)) + n) ^ 2 * (q + h + n) * bits 512 := by positivity
  have e0 : 0 ≤ (q + h + n) * (512 * m + 16) * bits 500 := by positivity
  have e1 : (q + h + n) * (512 * m + 16) * bits 500 ≤ 3 * W * (512 * (m + 1)) * bits 500 :=
    mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)) b500.le
  have k0 : 0 ≤ 2 ^ 12 * (32 * (m : ℝ) + 1) ^ 2 * bits 500 := by positivity
  simp only [boundAt, numbersAt, up 298 300 2 (by norm_num), up 332 333 1 (by norm_num), up 467 468 1 (by norm_num)]
  generalize (2 * √(2 * (d + h) * (q + h)) + n) ^ 2 * (q + h + n) * bits 512 = c at *
  generalize (q + h + n) * (512 * m + 16) * bits 500 = e at *
  generalize 2 ^ 12 * (32 * (m : ℝ) + 1) ^ 2 * bits 500 = k at *
  have y0 : 0 ≤ x + W ^ 3 * bits 504 + bits 300 := by positivity
  have l₀ := MoulinCores.Gained.lifted_le (y := x + bits 300 + c + bits 512) (by positivity) e0
  have i0 : 0 ≤ (lifted (x + bits 300 + c + bits 512) √e e + k) / (1 - most s.row) := div_nonneg (add_nonneg (sq_nonneg _) k0) r0.le
  have inner : (lifted (x + bits 300 + c + bits 512) √e e + k) / (1 - most s.row) ≤ 2 ^ (1.28 : ℝ) * (x + W ^ 3 * bits 504 + bits 300) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (rest_room s.row) y0)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) r0.le
  have pw := (Real.rpow_le_rpow i0 inner (show (0 : ℝ) ≤ 1 - 1 / 256 by norm_num)).trans
    ((mul_rpow_le (Real.one_le_rpow one_le_two (by norm_num)) y0 (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (MoulinTables.power_le (a := a) y0) (by positivity)))
  have p0 := Real.rpow_nonneg i0 (1 - 1 / 256 : ℝ)
  generalize ((lifted (x + bits 300 + c + bits 512) √e e + k) / (1 - most s.row)) ^ (1 - 1 / 256 : ℝ) = u at *
  have Q0 : (0 : ℝ) ≤ s.tries := Nat.cast_nonneg _
  have l := MoulinCores.Gained.lifted_le (y := s.factor * u + 2 * s.tries * bits s.row.farBits + (m + 1) * bits 333 + bits 300) (by positivity) e0
  have main : (1 + 1 / 2 ^ 20) * (s.factor * u) ≤ 2 ^ (extra s.row + a / 256) * max (x + W ^ 3 * bits 504 + bits 300) (bits a) := by
    rw [← mul_assoc]
    refine (mul_le_mul f pw p0 (by positivity)).trans_eq ?_
    rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 2; ring
  have g1 : (1 + 1 / 2 ^ 20) * ((2 ^ 20 + 1) * e) ≤ W * (m + 1) * bits 468 := by
    rw [up 468 500 32 (by norm_num)]
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) W) (show 0 ≤ (m : ℝ) + 1 by linarith)) b500.le]
  have g2 : 32 * m * bits 512 ≤ W * (m + 1) * bits 468 := by
    rw [up 468 512 44 (by norm_num)]
    nlinarith [mul_nonneg hm b512.le, mul_nonneg (mul_nonneg (sub_nonneg.2 W1) (show 0 ≤ (m : ℝ) + 1 by linarith)) b512.le]
  linarith [mul_nonneg Q0 b160.le, mul_nonneg (show 0 ≤ (m : ℝ) + 1 by linarith) b333.le]

theorem quantumNumbers (h₀ : QuantumBound) : QuantumNumbers := by
  intro s ν F q d h m W a ok caps sends hq hd hh hm
  exact (h₀ s ν F q d h m ok caps sends).trans (boundAt_le ok a (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) le_rfl
    (by exact_mod_cast hq) (by exact_mod_cast hd) (by exact_mod_cast hh) (by exact_mod_cast hm) (advantage_nonneg ..))

end LateApproval
