import MoulinCores.Proof.Quantum.Gains

/-! # The bound for quantum adversaries, and its numbers -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset Function Classical Join

theorem quantumBound (h₀ : AnyGains) : QuantumBound := by
  intro p C N F q d h m α ok hC hQ h2 h1024 caps sends n e
  have adv : 0 ≤ World.rom.nma65 true (forger N C (F.shadow ())) := ENNReal.toReal_nonneg
  have b := Join.bits_pos 512
  have := h₀ p C N (F.shadow ()) (Gains.quantum q d h) m α (World.rom.nma65 true (forger N C (F.shadow ())) +
    (2 * √(2 * (d + h) * (q + h)) + n) ^ 2 * (q + h + n) * bits 512 + bits 512) ok hC hQ h2 h1024
    ((Hop.meets _ _ _ _ _).2 F q d h caps) sends (by positivity) (le_of_eq (by
      simp only [Gains.quantum, n]
      norm_num
      ring))
  convert this using 2 <;> simp only [Gains.quantum, e, n] <;> push_cast <;> ring_nf

namespace Gained
/-- A root step costs a small factor and a large multiple of its error. -/
theorem lifted_le {y e : ℝ} (hy : 0 ≤ y) (he : 0 ≤ e) : lifted y √e e ≤ (1 + 1 / 2 ^ 20) * (y + (2 ^ 20 + 1) * e) := by
  have a := Real.sq_sqrt (add_nonneg hy he)
  have b := Real.sq_sqrt he
  have c := sq_nonneg (√(y + e) / 2 ^ 10 - 2 ^ 10 * √e)
  unfold lifted
  nlinarith
/-- The factor at the caps, with room for the root step. -/
theorem factor_room {k Q T : ℕ} (hk : Scale k) (hQ : Q ≤ 2 ^ 67) (hT : T ≤ 2 ^ 65) :
    smoothFactor ^ (3 * Q) * Real.exp (T * loss k 1024) * (1 + 1 / 2 ^ 20) ≤ 2 ^ (0.185 : ℝ) := by
  have h : (Q : ℝ) ≤ 2 ^ 67 := by exact_mod_cast hQ
  have h' : (T : ℝ) ≤ 2 ^ 65 := by exact_mod_cast hT
  have h1 : (T : ℝ) * loss k 1024 ≤ 0.127 :=
    calc (T : ℝ) * loss k 1024 ≤ T * (0.127 / 2 ^ 65) := mul_le_mul_of_nonneg_left (loss_le hk) (Nat.cast_nonneg _)
      _ ≤ 2 ^ 65 * (0.127 / 2 ^ 65) := by gcongr
      _ = _ := by norm_num
  have h2 : ((3 * Q : ℕ) : ℝ) / 2 ^ 108 ≤ 3 * 2 ^ 67 / 2 ^ 108 := by push_cast; gcongr
  have h3 : (1 + 1 / 2 ^ 20 : ℝ) ≤ Real.exp (1 / 2 ^ 20) := (add_comm _ _).trans_le (Real.add_one_le_exp _)
  calc _ ≤ Real.exp (((3 * Q : ℕ) : ℝ) / 2 ^ 108) * Real.exp (T * loss k 1024) * Real.exp (1 / 2 ^ 20) := by
        gcongr; exact smoothFactor_pow_le _
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, Real.rpow_def_of_pos two_pos]
      have := Real.log_two_gt_d9
      refine Real.exp_le_exp.2 ?_
      norm_num at *; linarith
/-- The oracle terms under one count `W`. -/
theorem terms_le {q d h n W Q : ℝ} (q0 : 0 ≤ q) (d0 : 0 ≤ d) (h0 : 0 ≤ h) (n1 : 1 ≤ n) (hq : q ≤ W) (hd : d ≤ W) (hh : h ≤ W) (hn : n ≤ W)
    (Q0 : 0 ≤ Q) (hQ : Q ≤ 2 ^ 67) : (2 * √(2 * (d + h) * (q + h)) + n) ^ 2 * (q + h + n) * bits 512 + bits 512 +
      (2 ^ 20 + 1) * ((q + h + n) * Q * bits 3072) ≤ W ^ 3 * bits 504 := by
  have W1 : 1 ≤ W := n1.trans hn
  have r : √(2 * (d + h) * (q + h)) ≤ 3 * W := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith [mul_le_mul (add_le_add hd hh) (add_le_add hq hh) (by linarith) (by linarith : 0 ≤ W + W)]⟩
  have a : (2 * √(2 * (d + h) * (q + h)) + n) ^ 2 * (q + h + n) ≤ (7 * W) ^ 2 * (3 * W) := by
    have := Real.sqrt_nonneg (2 * (d + h) * (q + h))
    gcongr <;> linarith
  have w3 : W ≤ W ^ 3 := le_self_pow₀ W1 (by norm_num)
  have b := Join.bits_pos 512
  have e1 : bits 504 = 256 * bits 512 := by
    rw [show (512 : ℝ) = 504 + (8 : ℕ) by norm_num, bits_add]; ring
  have e2 : (2 ^ 20 + 1) * (2 ^ 67 * bits 3072) ≤ bits 512 := by
    rw [show (3072 : ℝ) = 512 + (2560 : ℕ) by norm_num, bits_add, show 2560 = 100 + 2460 by norm_num, pow_add]
    have : (1 : ℝ) ≤ 2 ^ 2460 := one_le_pow₀ one_le_two
    generalize (2 : ℝ) ^ 2460 = u at this
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left this b.le]
  have c : (2 ^ 20 + 1) * ((q + h + n) * Q * bits 3072) ≤ 3 * W * bits 512 :=
    calc _ ≤ (2 ^ 20 + 1) * (3 * W * 2 ^ 67 * bits 3072) := by have := Join.bits_pos 3072; gcongr; linarith
      _ = 3 * W * ((2 ^ 20 + 1) * (2 ^ 67 * bits 3072)) := by ring
      _ ≤ _ := by gcongr
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_right a b.le, mul_le_mul_of_nonneg_right w3 b.le, mul_le_mul_of_nonneg_right W1 b.le]
end Gained

/-- The bound at the order 1,024, under one count W. -/
theorem Gained.boundAt_le {k : ℕ} (hk : Scale k) {N : Counts} (hQ : N.tries ≤ 2 ^ 67) (hT : N.tests ≤ 2 ^ 65) {q d h n W x : ℝ} (a : ℝ)
    (q0 : 0 ≤ q) (d0 : 0 ≤ d) (h0 : 0 ≤ h) (n1 : 1 ≤ n) (hq : q ≤ W) (hd : d ≤ W) (hh : h ≤ W) (hn : n ≤ W) (adv : 0 ≤ x) :
    boundAt k N 1024 (x + (2 * √(2 * (d + h) * (q + h)) + n) ^ 2 * (q + h + n) * bits 512 + bits 512)
      √((q + h + n) * N.tries * bits 3072) ((q + h + n) * N.tries * bits 3072) ≤
    bits 217 + N.tests * bits 166 + 2 ^ (0.185 + a / 1024) * max (x + W ^ 3 * bits 504) (bits a) := by
  have t := Gained.terms_le (Q := N.tries) q0 d0 h0 n1 hq hd hh hn (Nat.cast_nonneg _) (by exact_mod_cast hQ)
  have n0 : 0 ≤ n := by linarith
  have W0 : 0 ≤ W := by linarith
  have f := Gained.factor_room hk hQ hT
  have s1 : 1 ≤ smoothFactor ^ N.tries := one_le_pow₀ Join.one_le_smoothFactor
  have b1 := Join.bits_pos 512
  have b2 := Join.bits_pos 3072
  have b3 := Join.bits_pos 504
  refine add_le_add_right ?_ _
  have c0 : 0 ≤ (2 * √(2 * (d + h) * (q + h)) + n) ^ 2 * (q + h + n) * bits 512 := by positivity
  have e0 : 0 ≤ (q + h + n) * N.tries * bits 3072 := by positivity
  generalize (2 * √(2 * (d + h) * (q + h)) + n) ^ 2 * (q + h + n) * bits 512 = c at *
  generalize (q + h + n) * N.tries * bits 3072 = e at *
  have y0 : 0 ≤ x + W ^ 3 * bits 504 := by positivity
  rw [show 3 * N.tries = 2 * N.tries + N.tries by ring, pow_add] at f
  generalize smoothFactor ^ N.tries = s at *
  have l : lifted (s * (x + c + bits 512)) √e e ≤ (s * (1 + 1 / 2 ^ 20)) * (x + W ^ 3 * bits 504) :=
    calc _ ≤ (1 + 1 / 2 ^ 20) * (s * (x + c + bits 512) + (2 ^ 20 + 1) * e) := Gained.lifted_le (by positivity) e0
      _ ≤ (1 + 1 / 2 ^ 20) * (s * (x + c + bits 512) + s * ((2 ^ 20 + 1) * e)) :=
          mul_le_mul_of_nonneg_left (add_le_add_right (le_mul_of_one_le_left (by positivity) s1) _) (by positivity)
      _ = s * (1 + 1 / 2 ^ 20) * (x + (c + bits 512 + (2 ^ 20 + 1) * e)) := by ring
      _ ≤ _ := by gcongr
  have l' := (Real.rpow_le_rpow (sq_nonneg _) l (show (0 : ℝ) ≤ 1 - 1 / 1024 by norm_num)).trans
    ((mul_rpow_le (one_le_mul_of_one_le_of_one_le s1 (by norm_num)) y0 (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (power_le (a := a) y0) (by positivity)))
  have g0 : 0 ≤ smoothFactor ^ (2 * N.tries) * Real.exp (N.tests * loss k 1024) := by
    have := Join.one_le_smoothFactor; positivity
  have m0 : 0 ≤ max (x + W ^ 3 * bits 504) (bits a) := le_max_of_le_left y0
  calc _ ≤ smoothFactor ^ (2 * N.tries) * Real.exp (N.tests * loss k 1024) *
        (s * (1 + 1 / 2 ^ 20) * (2 ^ (a / 1024) * max (x + W ^ 3 * bits 504) (bits a))) := mul_le_mul_of_nonneg_left l' g0
    _ = smoothFactor ^ (2 * N.tries) * s * Real.exp (N.tests * loss k 1024) * (1 + 1 / 2 ^ 20) *
        (2 ^ (a / 1024) * max (x + W ^ 3 * bits 504) (bits a)) := by ring
    _ ≤ 2 ^ (0.185 : ℝ) * (2 ^ (a / 1024) * max (x + W ^ 3 * bits 504) (bits a)) := mul_le_mul_of_nonneg_right f (by positivity)
    _ = _ := by rw [← mul_assoc, ← Real.rpow_add two_pos]

theorem quantumNumbers (h₀ : QuantumBound) : QuantumNumbers := by
  intro p C N F q d h m W a ok hC hQ hT caps sends hq hd hh hm
  exact (h₀ p C N F q d h m 1024 ok hC hQ (by norm_num) le_rfl caps sends).trans (Gained.boundAt_le ok.scale hQ hT a (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg _; linarith) (by exact_mod_cast hq)
    (by exact_mod_cast hd) (by exact_mod_cast hh) (by exact_mod_cast hm) ENNReal.toReal_nonneg)

end MoulinCores
