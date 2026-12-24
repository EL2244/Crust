import MoulinCores.Proof.Tests.Total
import MoulinTables.Proof.Plan

/-! # The sum of the two parts of the moment, with the weight of a pass -/
noncomputable section
namespace MoulinTables.Tests
open Real Common
open MoulinCores (bits)
open MoulinCores.Tests (pow_near_one refusal_near bits_pos bits_le le_bits)

/-- The part of the refusals. -/
theorem refusal_part {p p₀ ε' R : ℝ} (p1 : p ≤ p₀) (p2 : 0 ≤ p₀) (p3 : p₀ ≤ 0.93) (e0 : 0 ≤ ε') (e2 : ε' ≤ 1 / 2 ^ 38) (R0 : 0 ≤ R)
    (d : |R - (1 - p)| ≤ p₀ * ε') :
    R ^ (256 : ℝ) / (1 - p) ^ (256 - 1 : ℝ) ≤ (1 - p) + 256 * (R - (1 - p)) + 0.501 * (256 ^ 2 * ((p₀ * ε') ^ 2 / (1 - p₀))) := by
  have q0 : 0 < 1 - p := by linarith
  have q1 : 0 < 1 - p₀ := by linarith
  obtain ⟨dev, hdev⟩ : ∃ dev, dev = R - (1 - p) := ⟨_, rfl⟩
  rw [← hdev] at d ⊢
  have dsq : dev ^ 2 ≤ (p₀ * ε') ^ 2 := sq_le_sq' (abs_le.1 d).1 (abs_le.1 d).2
  have hδ : R / (1 - p) = 1 + dev / (1 - p) := by rw [hdev]; field_simp; ring
  have small : |256 * (dev / (1 - p))| ≤ 1 / 1000 := by
    rw [abs_mul, abs_div, abs_of_nonneg (by norm_num), abs_of_pos q0, ← mul_div_assoc, div_le_iff₀ q0]
    have : |dev| ≤ ε' := d.trans (mul_le_of_le_one_left e0 (by linarith))
    linarith
  have r1 := pow_near_one (α := 256) (by norm_num) (δ := dev / (1 - p)) (by have := div_nonneg R0 q0.le; linarith) small
  have r2 : R ^ (256 : ℝ) / (1 - p) ^ (256 - 1 : ℝ) = (1 - p) * (R / (1 - p)) ^ (256 : ℝ) := by
    rw [div_rpow R0 q0.le, rpow_sub_one q0.ne']
    field_simp
  have r3 : (1 - p) * (256 * (dev / (1 - p))) ^ 2 ≤ 256 ^ 2 * ((p₀ * ε') ^ 2 / (1 - p₀)) := by
    have : (1 - p) * (256 * (dev / (1 - p))) ^ 2 = 256 ^ 2 * (dev ^ 2 / (1 - p)) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) dsq q1 (by linarith)) (sq_nonneg _)
  rw [r2, hδ]
  have := mul_le_mul_of_nonneg_left r1 q0.le
  have e : (1 - p) * (256 * (dev / (1 - p))) = 256 * dev := by field_simp
  linarith

/-- The two powers near one. -/
theorem two_powers {ε ε' : ℝ} (e0 : 0 ≤ ε) (ee : ε ≤ ε') (e2 : ε' ≤ 1 / 2 ^ 38) :
    (1 + ε) ^ (256 : ℝ) + (1 - ε) ^ (256 : ℝ) ≤ 2 + 1.002 * (256 ^ 2 * ε' ^ 2) := by
  have aε : |256 * ε| ≤ 1 / 1000 := by rw [abs_of_nonneg (by positivity)]; linarith
  have c1 := pow_near_one (α := 256) (by norm_num) (δ := ε) (by linarith) aε
  have c2 := pow_near_one (α := 256) (by norm_num) (δ := -ε) (by linarith) (by rwa [mul_neg, abs_neg])
  rw [← sub_eq_add_neg, mul_neg, neg_sq] at c2
  have c3 : (256 * ε) ^ 2 ≤ 256 ^ 2 * ε' ^ 2 := by rw [mul_pow]; gcongr
  linarith

/-- The arithmetic of hop 6. `P` is the part of the passes, and `A`, `R` and `F` are the true chances of a pass, a refusal and the far end. -/
theorem total_core {p p₀ ε ε' n₁ l₀ f₀ ξ N lam A R F P : ℝ} (p0 : 0 < p) (p1 : p ≤ p₀) (p2 : 1 / 2 ≤ p₀) (p3 : p₀ ≤ 0.93) (e0 : 0 ≤ ε)
    (n0 : 0 ≤ n₁) (l0 : 0 ≤ l₀) (X0 : 0 ≤ ξ) (e1 : ε + n₁ + 2 * l₀ ≤ ε') (e2 : ε' ≤ 1 / 2 ^ 38) (nl : ε * n₁ ≤ l₀) (fl : 2 * f₀ ≤ l₀)
    (X1 : ξ ≤ 1 / 2 ^ 59) (n1 : n₁ ≤ 1 / 2 ^ 52) (hN : |N - 1| ≤ n₁) (lam1 : lam ≤ l₀) (F0 : 0 ≤ F) (F1 : F ≤ f₀) (R0 : 0 ≤ R)
    (sum : F + R + A = 1) (up : A ≤ (1 + ε) * (p * N)) (dn : (1 - ε) * (p * N) ≤ A + p * lam)
    (hP : P + 2 * 256 * (p * N) + p ≤
      ((1 + ε) ^ (256 : ℝ) + (1 - ε) ^ (256 : ℝ)) * (p * (1 + 256 * (N - 1) + ξ)) + 256 * A + 256 * p + 256 * (p * lam)) :
    R ^ (256 : ℝ) / (1 - p) ^ (256 - 1 : ℝ) + P ≤
      1 + 256 * (1.005 * p₀ * (2 * ξ / 256 + l₀ + 256 * ε' ^ 2 * (1 + p₀ / (2 * (1 - p₀))))) := by
  have q1 : 0 < 1 - p₀ := by linarith
  have r := refusal_part p1 (by linarith) p3 (by linarith) e2 R0 (refusal_near p0 p1 p2 e0 n0 l0 e1 nl fl hN lam1 F0 F1 sum up dn)
  obtain ⟨m4, m5⟩ := abs_le.1 hN
  have M0 : 0 ≤ 1 + 256 * (N - 1) + ξ := by linarith
  have M1 : 1 + 256 * (N - 1) + ξ ≤ 1.001 := by linarith
  have c := mul_le_mul_of_nonneg_right (two_powers e0 (by linarith) e2) (mul_nonneg p0.le M0)
  have s0 : 0 ≤ ε' ^ 2 := sq_nonneg _
  have c4 : ε' ^ 2 * (p * (1 + 256 * (N - 1) + ξ)) ≤ ε' ^ 2 * (p₀ * 1.001) :=
    mul_le_mul_of_nonneg_left (mul_le_mul p1 M1 M0 (by linarith)) s0
  have c5 : p * ξ ≤ p₀ * ξ := mul_le_mul_of_nonneg_right p1 X0
  have c6 : p * lam ≤ p₀ * l₀ := (mul_le_mul_of_nonneg_left lam1 p0.le).trans (mul_le_mul_of_nonneg_right p1 l0)
  have w0 : 0 ≤ (p₀ * ε') ^ 2 / (1 - p₀) := div_nonneg (sq_nonneg _) q1.le
  have fin : 256 * (1.005 * p₀ * (2 * ξ / 256 + l₀ + 256 * ε' ^ 2 * (1 + p₀ / (2 * (1 - p₀))))) =
      2.01 * (p₀ * ξ) + 257.28 * (p₀ * l₀) + 1.005 * 256 ^ 2 * (ε' ^ 2 * p₀) + 0.5025 * (256 ^ 2 * ((p₀ * ε') ^ 2 / (1 - p₀))) := by
    field_simp; ring
  have a1 : 0 ≤ p₀ * ξ := mul_nonneg (by linarith) X0
  have a2 : 0 ≤ p₀ * l₀ := mul_nonneg (by linarith) l0
  have a3 : 0 ≤ ε' ^ 2 * p₀ := mul_nonneg s0 (by linarith)
  have eM : p * (1 + 256 * (N - 1) + ξ) = p + 256 * (p * N) - 256 * p + p * ξ := by ring
  have eC : (2 + 1.002 * (256 ^ 2 * ε' ^ 2)) * (p * (1 + 256 * (N - 1) + ξ)) =
      2 * (p * (1 + 256 * (N - 1) + ξ)) + 1.002 * 256 ^ 2 * (ε' ^ 2 * (p * (1 + 256 * (N - 1) + ξ))) := by ring
  have eD : ε' ^ 2 * (p₀ * 1.001) = 1.001 * (ε' ^ 2 * p₀) := by ring
  have h := hP.trans (add_le_add_left (add_le_add_left (add_le_add_left c _) _) _)
  rw [eC] at h
  rw [fin]
  rw [eD] at c4
  generalize ε' ^ 2 * (p * (1 + 256 * (N - 1) + ξ)) = u at h c4
  rw [eM] at h
  clear hP c eC eM eD fin up dn nl
  generalize R ^ (256 : ℝ) / (1 - p) ^ (256 - 1 : ℝ) = w at *
  generalize (p₀ * ε') ^ 2 / (1 - p₀) = z at *
  linarith

theorem level_mem (r : Row) : 0.08 ≤ r.level ∧ r.level ≤ 0.69 := by
  have v : 1.5 ≤ √r.v₁ ∧ √r.v₁ ≤ 1.7 :=
    ⟨le_sqrt_of_sq_le (by cases r <;> norm_num [Row.v₁, Row.v₂]), sqrt_le_iff.2 ⟨by norm_num, by cases r <;> norm_num [Row.v₁, Row.v₂]⟩⟩
  have s : 32000 ≤ r.step₁ ∧ r.step₁ ≤ 34000 := by cases r <;> norm_num [Row.step₁, Row.k₁, Row.k₂, Row.n, q]
  have lo : 48000 ≤ √r.v₁ * r.step₁ := by nlinarith [v.1, s.1]
  have hi : √r.v₁ * r.step₁ ≤ 57800 := by nlinarith [v.1, v.2, s.1, s.2]
  have b1 : 3140 / (√r.v₁ * r.step₁) ≤ 0.07 := by rw [div_le_iff₀ (by linarith)]; linarith
  have b0 : 0.05 ≤ 3140 / (√r.v₁ * r.step₁) := by rw [le_div_iff₀ (by linarith)]; linarith
  unfold Row.level
  generalize 3140 / (√r.v₁ * r.step₁) = B at b0 b1
  cases r <;> constructor <;> simp only <;> linarith
theorem rate_mem (r : Row) : 1 / 2 ≤ exp (-r.level) ∧ exp (-r.level) ≤ 0.93 := by
  have l := level_mem r
  constructor
  · rw [show (1 / 2 : ℝ) = exp (-log 2) by rw [exp_neg, exp_log two_pos, one_div]]
    exact exp_le_exp.2 (by linarith [log_two_gt_d9])
  · have e := add_one_le_exp r.level
    have : exp (-r.level) * exp r.level = 1 := by rw [← exp_add]; simp
    have p := exp_pos (-r.level)
    nlinarith
theorem test_le (r : Row) : bits r.testBits ≤ 1 / 2 ^ 39 := bits_le 39 (by cases r <;> norm_num [Row.testBits])
theorem excess_nonneg (ν : Pair) : 0 ≤ excess ν := by
  have := bits_pos 82.7; have := bits_pos 81; have := bits_pos 80
  unfold excess; positivity

end MoulinTables.Tests
