import Nunatak.Band.Proof.Dealer.Env
import Nunatak.Band.Proof.Dealer.Levels
import Common.Regularity.Proof.FineEnv
/-! # The dealer's envelopes bound the character sums of the pieces

A window of the nonce has 1,047,552 or 1,047,553 values; four thresholds cut it, and one level holds at least 981,552
values. A window of the commitment has at least 523,776 values, and ten thresholds cut it. In each case the sum of the
character sums of the marked pieces is at most the size of the window times the envelope. Small frequencies use the series
of the sine, middle ones the long level and the short rest, and large ones one over the sine for each level. -/
noncomputable section
namespace Nunatak.Band.Dealer
open Classical Finset Real Common Common.Regularity Common.Regularity.Num
open scoped BigOperators

/-- The numbers for a window of the nonce: the sum `T` is at most the size times the envelope. -/
theorem nonce_real {n m : ℕ} (hm : m ≤ 4190208) (hn1 : 1047552 ≤ n) (hn2 : n ≤ 1047553) {T : ℝ} (T0 : 0 ≤ T)
    (hT : T ≤ n) (h1 : T * sin (ang m) ≤ |sin (ang m * (981552 : ℕ))| + ang m * (n - (981552 : ℕ)))
    (h2 : T * sin (ang m) ≤ 5) : T ≤ n * phiDY m := by
  have n1 : (1047552 : ℝ) ≤ n := by exact_mod_cast hn1
  have n2 : (n : ℝ) ≤ 1047553 := by exact_mod_cast hn2
  have rest : ang m * (n - (981552 : ℕ)) ≤ 3.141593 * m / 8380417 * 66001 := by
    have a := ang_mul_le m 1
    have : (n : ℝ) - (981552 : ℕ) ≤ 66001 := by push_cast; linarith
    calc ang m * (n - (981552 : ℕ)) ≤ ang m * 66001 := mul_le_mul_of_nonneg_left this (ang_nonneg m)
      _ ≤ _ := by unfold ang; gcongr; exact pi_lt_d6.le
  unfold phiDY
  split_ifs with c0 c1 c2 c3 c4
  · rw [mul_one]; exact hT
  · subst c1
    have s := sin_ang_small (n := 1) (by norm_num)
    have v0 : 0 ≤ ang 1 * (981552 : ℕ) := mul_nonneg (ang_nonneg 1) (Nat.cast_nonneg _)
    have cc : 3.141593 * (1 : ℕ) / 8380417 * (981552 : ℕ) ≤ (1 : ℝ) := by norm_num
    have up := sin_le_series v0 (ang_mul_le 1 981552) cc
    rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi v0 (((ang_mul_le 1 981552).trans cc).trans
      (by linarith [pi_gt_three])))] at h1
    have low := mul_le_mul_of_nonneg_left s T0
    have key := low.trans (h1.trans (add_le_add up rest))
    norm_num at key ⊢
    nlinarith
  · subst c2
    have s := sin_ang_small (n := 2) (by norm_num)
    have v0 : 0 ≤ ang 2 * (981552 : ℕ) := mul_nonneg (ang_nonneg 2) (Nat.cast_nonneg _)
    have cc : 3.141593 * (2 : ℕ) / 8380417 * (981552 : ℕ) ≤ (1 : ℝ) := by norm_num
    have up := sin_le_series v0 (ang_mul_le 2 981552) cc
    rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi v0 (((ang_mul_le 2 981552).trans cc).trans
      (by linarith [pi_gt_three])))] at h1
    have low := mul_le_mul_of_nonneg_left s T0
    have key := low.trans (h1.trans (add_le_add up rest))
    norm_num at key ⊢
    nlinarith
  · have m3 : 3 ≤ m := by omega
    have m0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have s := Fine.sin_ang_mid (n := m) (by omega)
    have low := mul_le_mul_of_nonneg_left s T0
    have key := low.trans (h1.trans (add_le_add (abs_sin_le_one _) rest))
    have e : (n : ℝ) * (2.547 / m + 0.0631) = (n * 2.547 + n * 0.0631 * m) / m := by field_simp
    rw [e, le_div_iff₀ m0]
    nlinarith
  · have m0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have s := Fine.sin_ang_mid (n := m) c4
    have low := (mul_le_mul_of_nonneg_left s T0).trans h2
    rw [mul_div_assoc', le_div_iff₀ m0]
    nlinarith
  · have m0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have s := sin_ang_ge hm
    have low := (mul_le_mul_of_nonneg_left s T0).trans h2
    rw [mul_div_assoc', le_div_iff₀ m0]
    nlinarith

/-- The numbers for a window of the commitment. -/
theorem commit_real {n m : ℕ} (hm : m ≤ 4190208) (hn1 : 523776 ≤ n) {T : ℝ} (T0 : 0 ≤ T) (hT : T ≤ n)
    (h : T * sin (ang m) ≤ 11) : T ≤ n * phiDW m := by
  have n1 : (523776 : ℝ) ≤ n := by exact_mod_cast hn1
  unfold phiDW
  split_ifs with c1 c2
  · rw [mul_one]; exact hT
  · have m0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have s := Fine.sin_ang_mid (n := m) c2
    have low := (mul_le_mul_of_nonneg_left s T0).trans h
    rw [mul_div_assoc', le_div_iff₀ m0]
    nlinarith
  · have m0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have s := sin_ang_ge hm
    have low := (mul_le_mul_of_nonneg_left s T0).trans h
    rw [mul_div_assoc', le_div_iff₀ m0]
    nlinarith

/-- **A window of the nonce.** Four thresholds cut it, and at least 981,552 of its indices have passed the same ones. -/
theorem envelope_nonce (a : ℤ) {n : ℕ} (hn1 : 1047552 ≤ n) (hn2 : n ≤ 1047553) {β : Type} [Fintype β] (mark : Fq → β)
    (Q : Fin 4 → ℕ → Prop) (hQ : ∀ i, Rising (Q i))
    (hm : ∀ j j', j < n → j' < n → (∀ i, Q i j ↔ Q i j') → mark ((a + j : ℤ) : Fq) = mark ((a + j' : ℤ) : Fq))
    (B : Finset ℕ) (hB : B ⊆ range n) (hBQ : ∀ j ∈ B, ∀ j' ∈ B, ∀ i, Q i j ↔ Q i j') (hcard : 981552 ≤ #B) :
    Envelope psiDY (span a n) mark := by
  intro x
  have hq : n ≤ q := by unfold q; omega
  rw [card_span a hq]
  exact nonce_real (size_le x) hn1 hn2 (sum_nonneg fun _ _ => norm_nonneg _) (sum_marks_le_card a mark hq x)
    (sum_marks_sin_long a mark Q hq hQ hm B hB hBQ hcard x) ((sum_marks_sin_le a mark Q hq hQ hm x).trans (by norm_num))

/-- **A window of the commitment.** Ten thresholds cut it. -/
theorem envelope_commit (a : ℤ) {n : ℕ} (hn1 : 523776 ≤ n) (hn2 : n ≤ q) {β : Type} [Fintype β] (mark : Fq → β)
    (Q : Fin 10 → ℕ → Prop) (hQ : ∀ i, Rising (Q i))
    (hm : ∀ j j', j < n → j' < n → (∀ i, Q i j ↔ Q i j') → mark ((a + j : ℤ) : Fq) = mark ((a + j' : ℤ) : Fq)) :
    Envelope psiDW (span a n) mark := by
  intro x
  rw [card_span a hn2]
  exact commit_real (size_le x) hn1 (sum_nonneg fun _ _ => norm_nonneg _) (sum_marks_le_card a mark hn2 x)
    ((sum_marks_sin_le a mark Q hn2 hQ hm x).trans (by norm_num))

end Nunatak.Band.Dealer
