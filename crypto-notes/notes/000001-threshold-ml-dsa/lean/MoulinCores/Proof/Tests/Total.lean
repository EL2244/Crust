import MoulinCores.Proof.Tests.Consts
import MoulinCores.Proof.Tests.Convex

/-! # The sum of the two parts of the moment -/
noncomputable section
namespace MoulinCores.Tests
open Real

/-- The chance of a refusal lies near `1 - p`. -/
theorem refusal_near {p p₀ ε ε' n₁ l₀ f₀ N lam A R F : ℝ} (p0 : 0 < p) (p1 : p ≤ p₀) (p2 : 1 / 2 ≤ p₀)
    (e0 : 0 ≤ ε) (n0 : 0 ≤ n₁) (l0 : 0 ≤ l₀) (e1 : ε + n₁ + 2 * l₀ ≤ ε')
    (nl : ε * n₁ ≤ l₀) (fl : 2 * f₀ ≤ l₀) (hN : |N - 1| ≤ n₁) (lam1 : lam ≤ l₀)
    (F0 : 0 ≤ F) (F1 : F ≤ f₀) (sum : F + R + A = 1) (up : A ≤ (1 + ε) * (p * N)) (dn : (1 - ε) * (p * N) ≤ A + p * lam) :
    |R - (1 - p)| ≤ p₀ * ε' := by
  obtain ⟨N0, N1⟩ := abs_le.1 hN
  have eN : ε * N ≤ ε + l₀ := by
    have := mul_le_mul_of_nonneg_left (show N ≤ 1 + n₁ by linarith) e0
    linarith
  have e' : 0 ≤ ε' := by linarith
  have h1 : p * (1 - N + ε * N + lam) ≤ p * ε' := mul_le_mul_of_nonneg_left (by linarith) p0.le
  have h2 : p * ε' ≤ p₀ * ε' := mul_le_mul_of_nonneg_right p1 e'
  have h3 : p * (N - 1 + ε * N) ≤ p * (ε + n₁ + l₀) := mul_le_mul_of_nonneg_left (by linarith) p0.le
  have h4 : p * (ε + n₁ + l₀) ≤ p₀ * (ε + n₁ + l₀) := mul_le_mul_of_nonneg_right p1 (by linarith)
  have h5 : p₀ * (ε + n₁ + 2 * l₀) ≤ p₀ * ε' := mul_le_mul_of_nonneg_left e1 (by linarith)
  have h6 : 1 / 2 * l₀ ≤ p₀ * l₀ := mul_le_mul_of_nonneg_right p2 l0
  rw [abs_le]
  constructor <;> linarith

/-- The part of the refusals. -/
theorem refusal_part {α p p₀ ε' R : ℝ} (a0 : 0 ≤ α) (a3 : α ≤ 1024) (p1 : p ≤ p₀) (p2 : 0 ≤ p₀) (p3 : p₀ ≤ 0.93) (e0 : 0 ≤ ε')
    (e2 : ε' ≤ 1 / 2 ^ 40) (R0 : 0 ≤ R) (d : |R - (1 - p)| ≤ p₀ * ε') :
    R ^ α / (1 - p) ^ (α - 1) ≤ (1 - p) + α * (R - (1 - p)) + 0.501 * (α ^ 2 * (ε' ^ 2 * (p₀ / (1 - p₀)))) := by
  have q0 : 0 < 1 - p := by linarith
  have q1 : 0 < 1 - p₀ := by linarith
  obtain ⟨dev, hdev⟩ : ∃ dev, dev = R - (1 - p) := ⟨_, rfl⟩
  rw [← hdev] at d ⊢
  have dsq : dev ^ 2 ≤ (p₀ * ε') ^ 2 := sq_le_sq' (abs_le.1 d).1 (abs_le.1 d).2
  have hδ : R / (1 - p) = 1 + dev / (1 - p) := by rw [hdev]; field_simp; ring
  have small : |α * (dev / (1 - p))| ≤ 1 / 1000 := by
    rw [abs_mul, abs_div, abs_of_nonneg a0, abs_of_pos q0, ← mul_div_assoc, div_le_iff₀ q0]
    have : |dev| ≤ ε' := d.trans (mul_le_of_le_one_left e0 (by linarith))
    have : α * |dev| ≤ 1024 * (1 / 2 ^ 40) := mul_le_mul a3 (this.trans e2) (abs_nonneg _) (by norm_num)
    linarith
  have r1 := pow_near_one a0 (δ := dev / (1 - p)) (by have := div_nonneg R0 q0.le; linarith) small
  have r2 : R ^ α / (1 - p) ^ (α - 1) = (1 - p) * (R / (1 - p)) ^ α := by
    rw [div_rpow R0 q0.le, rpow_sub_one q0.ne']
    field_simp
  have r3 : (1 - p) * (α * (dev / (1 - p))) ^ 2 ≤ α ^ 2 * (ε' ^ 2 * (p₀ / (1 - p₀))) := by
    have : (1 - p) * (α * (dev / (1 - p))) ^ 2 = α ^ 2 * (dev ^ 2 / (1 - p)) := by field_simp
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← mul_div_assoc]
    refine div_le_div₀ (by positivity) (dsq.trans ?_) q1 (by linarith)
    rw [mul_pow, mul_comm, sq p₀]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left p2 (by linarith)) (sq_nonneg _)
  rw [r2, hδ]
  have := mul_le_mul_of_nonneg_left r1 q0.le
  have e : (1 - p) * (α * (dev / (1 - p))) = α * dev := by field_simp
  linarith

/-- The two powers near one, times a value of at most 1.001. -/
theorem pass_part {α ε ε' y : ℝ} (a0 : 0 ≤ α) (a3 : α ≤ 1024) (e0 : 0 ≤ ε) (ee : ε ≤ ε') (e2 : ε' ≤ 1 / 2 ^ 40) (y0 : 0 ≤ y)
    (y1 : y ≤ 1.001) : ((1 + ε) ^ α + (1 - ε) ^ α) * y ≤ 2 * y + 1.01 * (α ^ 2 * ε' ^ 2) := by
  have εs := ee.trans e2
  have aε : |α * ε| ≤ 1 / 1000 := by
    rw [abs_of_nonneg (by positivity)]
    have : α * ε ≤ 1024 * (1 / 2 ^ 40) := mul_le_mul a3 εs e0 (by norm_num)
    linarith
  have c1 := pow_near_one a0 (δ := ε) (by linarith) aε
  have c2 := pow_near_one a0 (δ := -ε) (by linarith) (by rwa [mul_neg, abs_neg])
  rw [← sub_eq_add_neg, mul_neg, neg_sq] at c2
  have c3 : (α * ε) ^ 2 ≤ α ^ 2 * ε' ^ 2 := by rw [mul_pow]; gcongr
  have c4 := mul_le_mul_of_nonneg_right (show (1 + ε) ^ α + (1 - ε) ^ α ≤ 2 + 1.002 * (α ^ 2 * ε' ^ 2) by linarith) y0
  have c5 := mul_le_mul_of_nonneg_left y1 (show 0 ≤ α ^ 2 * ε' ^ 2 by positivity)
  have c6 : 0 ≤ α ^ 2 * ε' ^ 2 := by positivity
  linarith

/-- The arithmetic of hop 6. `P` is the part of the passes, and `A`, `R` and `F` are the true chances of a pass, a refusal and the far end. -/
theorem total_core {α p p₀ ε ε' n₁ l₀ f₀ X N lam A R F P : ℝ} (a0 : 0 ≤ α) (a3 : α ≤ 1024) (p0 : 0 < p) (p1 : p ≤ p₀) (p2 : 1 / 2 ≤ p₀)
    (p3 : p₀ ≤ 0.93) (e0 : 0 ≤ ε) (n0 : 0 ≤ n₁) (l0 : 0 ≤ l₀) (X0 : 0 ≤ X) (e1 : ε + n₁ + 2 * l₀ ≤ ε') (e2 : ε' ≤ 1 / 2 ^ 40)
    (nl : ε * n₁ ≤ l₀) (fl : 2 * f₀ ≤ l₀) (X1 : X ≤ 1 / 2 ^ 81) (n1 : n₁ ≤ 1 / 2 ^ 69) (hN : |N - 1| ≤ n₁) (lam1 : lam ≤ l₀)
    (F0 : 0 ≤ F) (F1 : F ≤ f₀) (R0 : 0 ≤ R) (sum : F + R + A = 1) (up : A ≤ (1 + ε) * (p * N)) (dn : (1 - ε) * (p * N) ≤ A + p * lam)
    (hP : P + 2 * α * (p * N) + p ≤
      ((1 + ε) ^ α + (1 - ε) ^ α) * (p * (1 + α * (N - 1) + α ^ 2 * X)) + α * A + α * p + α * (p * lam)) :
    R ^ α / (1 - p) ^ (α - 1) + P ≤ 1 + α * (1.01 * (2 * α * X + l₀ + α * ε' ^ 2 * (1 + p₀ / (2 * (1 - p₀))))) := by
  have q1 : 0 < 1 - p₀ := by linarith
  have r := refusal_part a0 a3 p1 (by linarith) p3 (by linarith) e2 R0
    (refusal_near p0 p1 p2 e0 n0 l0 e1 nl fl hN lam1 F0 F1 sum up dn)
  have m1 : |α * (N - 1)| ≤ 1024 * (1 / 2 ^ 69) := by
    rw [abs_mul, abs_of_nonneg a0]; exact mul_le_mul a3 (hN.trans n1) (abs_nonneg _) (by norm_num)
  have m2 : α ^ 2 * X ≤ 1024 ^ 2 * (1 / 2 ^ 81) := mul_le_mul (by gcongr) X1 X0 (by norm_num)
  have m3 : 0 ≤ α ^ 2 * X := by positivity
  obtain ⟨m4, m5⟩ := abs_le.1 m1
  have M0 : 0 ≤ 1 + α * (N - 1) + α ^ 2 * X := by linarith
  have pl : p ≤ 1 := by linarith
  have c := pass_part (y := p * (1 + α * (N - 1) + α ^ 2 * X)) a0 a3 e0 (by linarith) e2 (mul_nonneg p0.le M0)
    ((mul_le_of_le_one_left M0 pl).trans (by linarith))
  have c5 : p * (α ^ 2 * X) ≤ α ^ 2 * X := mul_le_of_le_one_left m3 pl
  have c6 : α * (p * lam) ≤ α * l₀ :=
    mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left lam1 p0.le).trans (mul_le_of_le_one_left l0 pl)) a0
  have c7 : α * (R - (1 - p) + A) ≤ α * p := mul_le_mul_of_nonneg_left (by linarith) a0
  have w0 : 0 ≤ α ^ 2 * (ε' ^ 2 * (p₀ / (1 - p₀))) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (div_nonneg (by linarith) q1.le))
  have fin : α * (1.01 * (2 * α * X + l₀ + α * ε' ^ 2 * (1 + p₀ / (2 * (1 - p₀))))) =
      2.02 * (α ^ 2 * X) + 1.01 * (α * l₀) + 1.01 * (α ^ 2 * ε' ^ 2) + 0.505 * (α ^ 2 * (ε' ^ 2 * (p₀ / (1 - p₀)))) := by
    field_simp; ring
  have al : 0 ≤ α * l₀ := by positivity
  rw [fin]
  linarith

end MoulinCores.Tests
