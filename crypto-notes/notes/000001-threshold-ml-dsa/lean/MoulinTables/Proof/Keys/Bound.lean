import MoulinTables.Statement.Quantum
import MoulinTables.Proof.Join
import MoulinTables.Proof.Two.Figures
import MoulinCores.Proof.Quantum.Bound

/-! # The bound for quantum adversaries, and its numbers -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Function Classical
open MoulinCores (bits smoothFactor lifted)
open MoulinCores.Join

theorem quantumBound (h₀ : AnyGains) : QuantumBound := by
  intro s F q d h m ok caps sends n e
  have adv : 0 ≤ World.rom.nma65 true (s.forger (F.shadow ())) := ENNReal.toReal_nonneg
  have b := bits_pos 512
  have := h₀ s (F.shadow ()) (Gains.quantum q d h) m (World.rom.nma65 true (s.forger (F.shadow ())) +
    (2 * √(2 * (d + h) * (q + h)) + n) ^ 2 * (q + h + n) * bits 512 + bits 512) ok
    ((Hop.meets _ _ _ _ _).2 F q d h caps) sends (by positivity) (le_of_eq (by
      simp only [Gains.quantum, n]
      norm_num
      ring))
  convert this using 2 <;> simp only [Gains.quantum, e, n] <;> push_cast <;> ring_nf

namespace Keys
theorem tries_le : ∀ {s : Setup}, s.Ok → s.tries ≤ 2 ^ 65
  | .three .., ok => ok.2.2.2
  | .two .., ok => ok.2.2.2
/-- The factor at the cap, with room for the root step. -/
theorem factor_room {s : Setup} (ok : s.Ok) : (1 + 1 / 2 ^ 20) * s.factor ≤ 2 ^ s.extra := by
  have room {b c f : ℝ} (h : f ≤ 2 ^ b) (e : c = b + 0.001) : (1 + 1 / 2 ^ 20) * f ≤ 2 ^ c := by
    have : (1 + 1 / 2 ^ 20 : ℝ) ≤ 2 ^ (0.001 : ℝ) := by
      rw [Real.rpow_def_of_pos two_pos]
      have := Real.log_two_gt_d9
      exact le_trans (by norm_num at *; linarith) (Real.add_one_le_exp _)
    rw [e, Real.rpow_add two_pos, mul_comm (2 ^ b : ℝ)]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (mul_le_mul_of_nonneg_right this (by positivity))
  cases s with
  | three p C C' Q => exact room (b := 0.189) (factor_le_of (tries_le ok) Join.loss_le (by norm_num) (by norm_num)) (by norm_num [Setup.extra])
  | two p C C' Q => exact room (b := 0.209) (factor_le_of (tries_le ok) (loss_le _) (by norm_num) (by norm_num)) (by norm_num [Setup.extra])

/-- The bound under one count `W`. -/
theorem boundAt_le {s : Setup} (ok : s.Ok) {m W : ℕ} {q d h n x : ℝ} (a : ℝ) (q0 : 0 ≤ q) (d0 : 0 ≤ d) (h0 : 0 ≤ h) (n1 : 2 ^ 18 ≤ n)
    (hq : q ≤ W) (hd : d ≤ W) (hh : h ≤ W) (hn : n ≤ W) (adv : 0 ≤ x) :
    s.boundAt m (x + (2 * √(2 * (d + h) * (q + h)) + n) ^ 2 * (q + h + n) * bits 512 + bits 512)
      √((q + h + n) * (512 * m + 16) * bits 500) ((q + h + n) * (512 * m + 16) * bits 500) ≤ s.numbers W m a x := by
  have t := MoulinCores.Gained.terms_le (Q := 0) q0 d0 h0 (by linarith) hq hd hh hn le_rfl (by positivity)
  rw [mul_zero, zero_mul, mul_zero, add_zero] at t
  have f := factor_room ok
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have W1 : (2 : ℝ) ^ 18 ≤ W := by linarith
  have b512 := bits_pos 512; have b500 := bits_pos 500; have b504 := bits_pos 504; have b160 := bits_pos s.row.farBits; have b333 := bits_pos 333
  have b300 := bits_pos 300; have b468 := bits_pos 468
  have up (x y : ℝ) (n : ℕ) (e : y = x + n) : bits x = 2 ^ n * bits y := by rw [e, bits_add]; field_simp
  have f0 : 0 ≤ s.factor := by have := one_le_smoothFactor; simp only [Setup.factor]; positivity
  have c0 : 0 ≤ (2 * √(2 * (d + h) * (q + h)) + n) ^ 2 * (q + h + n) * bits 512 := by have : 0 ≤ n := by linarith
                                                                                      positivity
  have e0 : 0 ≤ (q + h + n) * (512 * m + 16) * bits 500 := by have : 0 ≤ n := by linarith
                                                              positivity
  have e1 : (q + h + n) * (512 * m + 16) * bits 500 ≤ 3 * W * (512 * (m + 1)) * bits 500 :=
    mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)) b500.le
  generalize (2 * √(2 * (d + h) * (q + h)) + n) ^ 2 * (q + h + n) * bits 512 = c at *
  generalize (q + h + n) * (512 * m + 16) * bits 500 = e at *
  have y0 : 0 ≤ x + W ^ 3 * bits 504 := by positivity
  have pw : (x + c + bits 512) ^ (1 - 1 / 256 : ℝ) ≤ 2 ^ (a / 256) * max (x + W ^ 3 * bits 504) (bits a) :=
    (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)).trans (power_le y0)
  have p0 : 0 ≤ (x + c + bits 512) ^ (1 - 1 / 256 : ℝ) := by positivity
  simp only [Setup.boundAt, Setup.numbers, up 298 300 2 (by norm_num), up 332 333 1 (by norm_num), up 467 468 1 (by norm_num)]
  generalize (x + c + bits 512) ^ (1 - 1 / 256 : ℝ) = u at *
  have Q0 : (0 : ℝ) ≤ s.tries := Nat.cast_nonneg _
  have l := MoulinCores.Gained.lifted_le (y := s.factor * u + 2 * s.tries * bits s.row.farBits + (m + 1) * bits 333 + bits 300) (by positivity) e0
  have main : (1 + 1 / 2 ^ 20) * (s.factor * u) ≤ 2 ^ (s.extra + a / 256) * max (x + W ^ 3 * bits 504) (bits a) := by
    rw [← mul_assoc, Real.rpow_add two_pos, mul_assoc (2 ^ s.extra : ℝ)]
    exact mul_le_mul f pw p0 (by positivity)
  have g1 : (1 + 1 / 2 ^ 20) * ((2 ^ 20 + 1) * e) ≤ W * (m + 1) * bits 468 := by
    rw [up 468 500 32 (by norm_num)]
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) W) (show 0 ≤ (m : ℝ) + 1 by linarith)) b500.le]
  have g2 : 32 * m * bits 512 ≤ W * (m + 1) * bits 468 := by
    rw [up 468 512 44 (by norm_num)]
    nlinarith [mul_nonneg hm b512.le, mul_nonneg (mul_nonneg (sub_nonneg.2 W1) (show 0 ≤ (m : ℝ) + 1 by linarith)) b512.le]
  nlinarith [mul_nonneg Q0 b160.le, mul_nonneg (show 0 ≤ (m : ℝ) + 1 by linarith) b333.le]
end Keys

theorem quantumNumbers (h₀ : QuantumBound) : QuantumNumbers := by
  intro s F q d h m W a ok caps sends hq hd hh hm
  exact (h₀ s F q d h m ok caps sends).trans (Keys.boundAt_le ok a (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg _; linarith) (by exact_mod_cast hq) (by exact_mod_cast hd) (by exact_mod_cast hh)
    (by exact_mod_cast hm) ENNReal.toReal_nonneg)

end MoulinTables
