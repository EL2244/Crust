import Nunatak.Band.Proof.Mean.Caps
import Nunatak.Band.Proof.Mean.RunsGrid
import Common.Regularity.Proof.WindowsMean
/-! # From the mean of a part to the mean of its root

A range of slot counts adds the root of a constant times a part of the Fourier sum. If the mean of the part is at most
`(hi + 1 - lo)/2^E` and the constant at most `2^c`, the mean of the root is at most `2^-214` once
`2^(c + 1) (hi + 1 - lo) 2^428 ≤ 2^E`, by the inequality between the arithmetic and geometric means. -/
noncomputable section
namespace Nunatak.Band.Mean
open Finset Common Common.Regularity Common.Regularity.Windows
open scoped BigOperators

theorem perZ_pos {w : Env.Weights} (h : w.Ok) : 0 < Env.perZ w := by
  obtain ⟨t0, t1, s0, s1, -, -, -, -, u0, -⟩ := h
  have c := consts.1
  have a : 0 ≤ Env.chiZ - Env.crossFine := by norm_num [Env.chiZ, Env.crossFine, q]
  have b : (0 : ℝ) ≤ Env.crossFine := by norm_num [Env.crossFine, q]
  have c1 : Env.chiZ < 1 := by norm_num [Env.chiZ, q]
  unfold Env.perZ
  have : 0 < (1 - Env.chiZ) / (1 - w.th) := div_pos (by linarith) (by linarith)
  have : 0 ≤ w.tau * (Env.chiZ - Env.crossFine) / (w.th * (1 - w.th3)) :=
    div_nonneg (mul_nonneg u0.le a) (mul_nonneg t0.le (by linarith))
  have : 0 ≤ w.tau * Env.crossFine / (w.th * w.th3) := div_nonneg (mul_nonneg u0.le b) (mul_nonneg t0.le s0.le)
  linarith

theorem perR_pos {w : Env.Weights} (h : w.Ok) : 0 < Env.perR w := by
  obtain ⟨-, -, -, -, t0, t1, s0, s1, u0, -⟩ := h
  have a : 0 ≤ Env.chiR - Env.crossFine := by norm_num [Env.chiR, Env.crossFine, q]
  have b : (0 : ℝ) ≤ Env.crossFine := by norm_num [Env.crossFine, q]
  have c1 : Env.chiR < 1 := by norm_num [Env.chiR, q]
  unfold Env.perR
  have : 0 < (1 - Env.chiR) / (1 - w.th') := div_pos (by linarith) (by linarith)
  have : 0 ≤ w.tau * (Env.chiR - Env.crossFine) / (w.th' * (1 - w.th3')) :=
    div_nonneg (mul_nonneg u0.le a) (mul_nonneg t0.le (by linarith))
  have : 0 ≤ w.tau * Env.crossFine / (w.th' * w.th3') := div_nonneg (mul_nonneg u0.le b) (mul_nonneg t0.le s0.le)
  linarith

theorem capC_nonneg {w : Env.Weights} (h : w.Ok) : 0 ≤ Env.capC w := by
  have := perZ_pos h
  have := perR_pos h
  have u0 := h.2.2.2.2.2.2.2.2.1
  unfold Env.capC
  positivity

theorem capS_nonneg {th tau : ℝ} (t0 : 0 < th) (t1 : th < 1) (u0 : 0 < tau) : 0 ≤ Env.capS th tau := by
  have c := consts.2.2.2.2.2
  unfold Env.capS
  have : 0 ≤ (1 - Env.crossR) / (1 - th) + tau * Env.crossR / th :=
    add_nonneg (div_nonneg (by linarith) (by linarith)) (div_nonneg (mul_nonneg u0.le c.1) t0.le)
  positivity

/-- The mean of a root, from the mean of the part and a bound on the constant. -/
theorem root_le {X : Mat → ℝ} (X0 : ∀ A, 0 ≤ X A) {k : ℝ} (k0 : 0 ≤ k) {c lo hi E : ℕ} (hk : k ≤ 2 ^ c * 2)
    (hX : 𝔼 A, X A ≤ (hi + 1 - lo : ℕ) / 2 ^ E) (hE : 2 ^ (c + 1) * (hi + 1 - lo) * 2 ^ 428 ≤ 2 ^ E) :
    𝔼 A, √(k * X A) ≤ 1 / 2 ^ 214 := by
  refine expect_sqrt_le X0 k0 (by positivity) hX ?_
  have e : ((2 ^ (c + 1) * (hi + 1 - lo) * 2 ^ 428 : ℕ) : ℝ) ≤ ((2 ^ E : ℕ) : ℝ) := by exact_mod_cast hE
  push_cast at e
  have n0 : (0 : ℝ) ≤ ((hi + 1 - lo : ℕ) : ℝ) := Nat.cast_nonneg _
  generalize ((hi + 1 - lo : ℕ) : ℝ) = N at n0 e ⊢
  have hk' : k ≤ 2 ^ (c + 1) := by rw [pow_succ]; exact hk
  have h1 : k * (N / 2 ^ E) ≤ 2 ^ (c + 1) * N / 2 ^ E := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hk' (div_nonneg n0 (by positivity))
  refine h1.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have key : (2 : ℝ) ^ 428 * ((1 : ℝ) / 2 ^ 214) ^ 2 = 1 := by
    rw [div_pow, one_pow, ← pow_mul, mul_one_div_cancel (by positivity)]
  calc (2 : ℝ) ^ (c + 1) * N = 2 ^ (c + 1) * N * (2 ^ 428 * (1 / 2 ^ 214) ^ 2) := by rw [key, mul_one]
    _ = 2 ^ (c + 1) * N * 2 ^ 428 * (1 / 2 ^ 214) ^ 2 := by ring
    _ ≤ 2 ^ E * (1 / 2 ^ 214) ^ 2 := mul_le_mul_of_nonneg_right e (by positivity)
    _ = (1 / 2 ^ 214) ^ 2 * 2 ^ E := mul_comm _ _

/-- One range of the opened views. -/
theorem openRoot {w : Env.Weights} (h : w.Ok) {c lo hi E : ℕ} (hc : Env.capC w ≤ 2 ^ c)
    (hX : 𝔼 A, part lo hi (nsqZ w) (nsqR w) A ≤ (hi + 1 - lo : ℕ) / 2 ^ E)
    (hE : 2 ^ (c + 1) * (hi + 1 - lo) * 2 ^ 428 ≤ 2 ^ E) :
    𝔼 A, √(Env.capC w * part lo hi (Env.sqZ w) (Env.sqR w) A) ≤ 1 / 2 ^ 214 := by
  have e (A : Mat) : Env.capC w * part lo hi (Env.sqZ w) (Env.sqR w) A =
      (Env.capC w * (topZ w ^ 1280 * topR w ^ 1536)) * part lo hi (nsqZ w) (nsqR w) A := by
    rw [part_sq lo hi h]; ring
  simp_rw [e]
  have t0 : 0 ≤ topZ w ^ 1280 * topR w ^ 1536 := by have := topZ_pos h; have := topR_pos h; positivity
  exact root_le (fun A => zero_le_part (shape_nsqZ h) (shape_nsqR h) A) (mul_nonneg (capC_nonneg h) t0)
    (mul_le_mul hc (top_le h) t0 (by positivity)) hX hE

/-- One range of the stopped views. -/
theorem stopRoot {th tau : ℝ} (t0 : 0 < th) (t1 : th < 1) (u0 : 0 < tau) {c lo hi E : ℕ} (hc : Env.capS th tau ≤ 2 ^ c)
    (hX : 𝔼 A, part lo hi Env.sqZs (Env.sqRs th) A ≤ (hi + 1 - lo : ℕ) / 2 ^ E)
    (hE : 2 ^ (c + 1) * (hi + 1 - lo) * 2 ^ 428 ≤ 2 ^ E) :
    𝔼 A, √(Env.capS th tau * part lo hi Env.sqZs (Env.sqRs th) A) ≤ 1 / 2 ^ 214 :=
  root_le (fun A => zero_le_part shape_sqZs (shape_sqRs t0.le t1.le) A) (capS_nonneg t0 t1 u0)
    (hc.trans (le_mul_of_one_le_right (by positivity) one_le_two)) hX hE

end Nunatak.Band.Mean
