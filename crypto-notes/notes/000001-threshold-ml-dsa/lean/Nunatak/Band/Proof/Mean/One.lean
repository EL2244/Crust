import Nunatak.Band.Proof.Mean.Shapes
import Common.Regularity.Proof.WindowsLow
/-! # The sums of the squared envelopes, by Parseval's identity

The sum over all frequencies of a squared modulus of a window of `W` values is `q/W`. A window of `W + 1` values differs
from one of `W` values by one point, so its modulus is at most that of `W` values plus `1/(W + 1)`; this bounds the larger of
the two moduli in the last cell. -/
noncomputable section
namespace Nunatak.Band.Mean
open Finset Common Common.Regularity Common.Regularity.Windows Common.Regularity.Num
open scoped BigOperators

theorem dir_succ_le {W : ℕ} (W0 : 0 < W) (hW : W + 1 ≤ q) (x : Fq) : dir (W + 1) x ≤ dir W x + 1 / (W + 1) := by
  have h1 : hat (span 0 (W + 1)) x = hat (span 0 W) x + ZMod.stdAddChar (x * (W : Fq)) := by
    rw [hat_range hW, hat_range (by omega), sum_range_succ]
  have h2 : ‖hat (span 0 (W + 1)) x‖ ≤ ‖hat (span 0 W) x‖ + 1 := by
    rw [h1]
    exact (norm_add_le _ _).trans (by rw [norm_char])
  have w0 : (0 : ℝ) < W := by exact_mod_cast W0
  have n0 := norm_nonneg (hat (span 0 W) x)
  unfold dir
  push_cast
  calc ‖hat (span 0 (W + 1)) x‖ / (W + 1) ≤ (‖hat (span 0 W) x‖ + 1) / (W + 1) := by gcongr
    _ = ‖hat (span 0 W) x‖ / (W + 1) + 1 / (W + 1) := add_div _ _ _
    _ ≤ ‖hat (span 0 W) x‖ / W + 1 / (W + 1) := by gcongr; linarith

theorem power_two_le {f g : Fq → ℝ} {c : ℝ} (f0 : ∀ x, 0 ≤ f x)
    (h : ∀ x, f x ≤ g x + c) : power f 2 ≤ power g 2 + 2 * c * power g 1 + q * c ^ 2 := by
  have e : (q : ℝ) * c ^ 2 = ∑ _x : Fq, c ^ 2 := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [e, power, power, power, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have := pow_le_pow_left₀ (f0 x) (h x) 2
  nlinarith

theorem power_max_succ {W : ℕ} (W0 : 0 < W) (hW : 2 * (W + 1) ≤ q) :
    power (fun x => max (dir W x) (dir (W + 1) x)) 2 ≤ q / W + 2 / (W + 1) * (1 + 2 * (8380417 / (2 * W) * 17)) +
      q / (W + 1) ^ 2 := by
  have c0 : (0 : ℝ) ≤ 1 / (W + 1) := by positivity
  refine (power_two_le (fun x => le_max_of_le_left (dir_nonneg W x)) fun x =>
    max_le (le_add_of_nonneg_right c0) (dir_succ_le W0 (by omega) x)).trans ?_
  rw [(dirichlet W W0 (by omega)).2.1]
  have p1 := power_one dirichlet W0 (by omega)
  have : (0 : ℝ) ≤ 2 * (1 / (W + 1)) := by positivity
  calc (q : ℝ) / W + 2 * (1 / (W + 1)) * power (dir W) 1 + q * (1 / (W + 1)) ^ 2 ≤
      q / W + 2 * (1 / (W + 1)) * (1 + 2 * (8380417 / (2 * W) * 17)) + q * (1 / (W + 1)) ^ 2 := by gcongr
    _ = _ := by rw [one_div_pow, mul_one_div, mul_one_div]

/-- Parseval's bound on the sum of the mean squared modulus over the lengths of the nonce's window. -/
def sumZ2 : ℝ := (1 - Env.lastZ) * (q / 32768) + Env.lastZ * (q / 31744 + 2 / 31745 * (1 + 2 * (8380417 / (2 * 31744) * 17)) +
  q / 31745 ^ 2)
/-- The same for the commitment's window. -/
def sumR2 : ℝ := (1 - Env.lastR) * (q / 8192) + Env.lastR * (q / 7680 + 2 / 7681 * (1 + 2 * (8380417 / (2 * 7680) * 17)) +
  q / 7681 ^ 2)

theorem power_lenZ2 : power Env.lenZ2 1 ≤ sumZ2 := by
  have e : power Env.lenZ2 1 = (1 - Env.lastZ) * power (dir 32768) 2 + Env.lastZ * power Env.dirLZ 2 := by
    simp only [power, pow_one, Env.lenZ2, sum_add_distrib, ← mul_sum]
  have m : power Env.dirLZ 2 ≤ q / 31744 + 2 / 31745 * (1 + 2 * (8380417 / (2 * 31744) * 17)) + q / 31745 ^ 2 := by
    have := power_max_succ (W := 31744) (by norm_num) (by norm_num [q])
    exact this.trans_eq (by norm_num)
  have d : power (dir 32768) 2 = (q : ℝ) / 32768 := by
    rw [(dirichlet 32768 (by norm_num) (by norm_num [q])).2.1]; norm_num
  rw [e, d, sumZ2]
  have := mul_le_mul_of_nonneg_left m consts.2.2.1.1
  linarith

theorem power_lenR2 : power Env.lenR2 1 ≤ sumR2 := by
  have e : power Env.lenR2 1 = (1 - Env.lastR) * power (dir 8192) 2 + Env.lastR * power Env.dirLR 2 := by
    simp only [power, pow_one, Env.lenR2, sum_add_distrib, ← mul_sum]
  have m : power Env.dirLR 2 ≤ q / 7680 + 2 / 7681 * (1 + 2 * (8380417 / (2 * 7680) * 17)) + q / 7681 ^ 2 := by
    have := power_max_succ (W := 7680) (by norm_num) (by norm_num [q])
    exact this.trans_eq (by norm_num)
  have d : power (dir 8192) 2 = (q : ℝ) / 8192 := by
    rw [(dirichlet 8192 (by norm_num) (by norm_num [q])).2.1]; norm_num
  rw [e, d, sumR2]
  have := mul_le_mul_of_nonneg_left m consts.2.2.2.1.1
  linarith

theorem power_nsqZ_one {w : Env.Weights} (h : w.Ok) :
    power (nsqZ w) 1 ≤ (1 - w.th) * sumZ2 + w.th * (1 - w.th3) * (q / 8 + 1) + w.th * w.th3 * q := by
  have p := topZ_pos h
  have s := shape_nsqZ h
  obtain ⟨t0, t1, s0, s1, -⟩ := h
  have q0 : (0 : ℝ) < q := by norm_num [q]
  have e : power (Env.sqZ w) 1 = (1 - w.th) * power Env.lenZ2 1 + w.th * (1 - w.th3) * (power (dir 8) 2 + 1) +
      w.th * w.th3 * q := by
    simp only [power, pow_one, Env.sqZ, sum_add_distrib, ← mul_sum, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
  have le : power (nsqZ w) 1 ≤ power (Env.sqZ w) 1 := by
    simp only [power, pow_one, nsqZ]
    refine sum_le_sum fun x _ => div_le_self ?_ ?_
    · exact (div_nonneg_iff.1 ((s.2 x).1)).elim (fun a => a.1) fun a => absurd a.2 (not_le.2 p)
    · unfold topZ; have : 0 ≤ w.th * (1 - w.th3) / q := div_nonneg (by nlinarith) q0.le; linarith
  refine le.trans ?_
  have d : power (dir 8) 2 = (q : ℝ) / 8 := by
    rw [(dirichlet 8 (by norm_num) (by norm_num [q])).2.1]; norm_num
  rw [e, d]
  have := mul_le_mul_of_nonneg_left power_lenZ2 (show 0 ≤ 1 - w.th by linarith)
  linarith

theorem power_nsqR_one {w : Env.Weights} (h : w.Ok) :
    power (nsqR w) 1 ≤ (1 - w.th') * sumR2 + w.th' * (1 - w.th3') * (q / 4 + 1) + w.th' * w.th3' * q := by
  have p := topR_pos h
  have s := shape_nsqR h
  obtain ⟨-, -, -, -, t0, t1, s0, s1, -⟩ := h
  have q0 : (0 : ℝ) < q := by norm_num [q]
  have e : power (Env.sqR w) 1 = (1 - w.th') * power Env.lenR2 1 + w.th' * (1 - w.th3') * (power (dir 4) 2 + 1) +
      w.th' * w.th3' * q := by
    simp only [power, pow_one, Env.sqR, sum_add_distrib, ← mul_sum, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
  have le : power (nsqR w) 1 ≤ power (Env.sqR w) 1 := by
    simp only [power, pow_one, nsqR]
    refine sum_le_sum fun x _ => div_le_self ?_ ?_
    · exact (div_nonneg_iff.1 ((s.2 x).1)).elim (fun a => a.1) fun a => absurd a.2 (not_le.2 p)
    · unfold topR; have : 0 ≤ w.th' * (1 - w.th3') / q := div_nonneg (by nlinarith) q0.le; linarith
  refine le.trans ?_
  have d : power (dir 4) 2 = (q : ℝ) / 4 := by
    rw [(dirichlet 4 (by norm_num) (by norm_num [q])).2.1]; norm_num
  rw [e, d]
  have := mul_le_mul_of_nonneg_left power_lenR2 (show 0 ≤ 1 - w.th' by linarith)
  linarith

theorem power_sqRs_one {th : ℝ} (t1 : th ≤ 1) : power (Env.sqRs th) 1 ≤ (1 - th) * sumR2 + th * q := by
  have e : power (Env.sqRs th) 1 = (1 - th) * power Env.lenR2 1 + th * q := by
    simp only [power, pow_one, Env.sqRs, sum_add_distrib, ← mul_sum, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    ring
  rw [e]
  have := mul_le_mul_of_nonneg_left power_lenR2 (show 0 ≤ 1 - th by linarith)
  linarith

end Nunatak.Band.Mean
