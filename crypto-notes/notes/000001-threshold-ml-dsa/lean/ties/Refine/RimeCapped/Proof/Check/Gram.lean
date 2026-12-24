import Refine.RimeCapped.Statement.Tests
/-! # The squared norm of a product, from two autocorrelations -/
namespace Refine.RimeCapped.Gram
open Finset

/-- A sum over 256 places of a function of period 256 does not depend on where it starts. -/
theorem sum_shift {h : ℤ → ℤ} (hp : ∀ n, h (n + 256) = h n) (s : ℤ) :
    ∑ i ∈ range 256, h (i + s) = ∑ i ∈ range 256, h i := by
  have step (t : ℤ) : ∑ i ∈ range 256, h (i + (t + 1)) = ∑ i ∈ range 256, h (i + t) := by
    have a := sum_range_succ (fun i : ℕ => h (i + t)) 256
    have b := sum_range_succ' (fun i : ℕ => h (i + t)) 256
    have c : h ((256 : ℕ) + t) = h ((0 : ℕ) + t) := by rw [← hp ((0 : ℕ) + t)]; congr 1; push_cast; ring
    have d : ∑ i ∈ range 256, h (i + (t + 1)) = ∑ i ∈ range 256, h ((i + 1 : ℕ) + t) :=
      sum_congr rfl fun i _ => by congr 1; push_cast; ring
    omega
  induction s using Int.induction_on with
  | zero => simp
  | succ n ih => rw [step, ih]
  | pred n ih => rw [← ih, ← step (-(n : ℤ) - 1)]; congr 2; ext i; congr 1; ring
def Anti (F : ℤ → ℤ) : Prop := ∀ n, F (n + 256) = -F n
def acorr (F : ℤ → ℤ) (j : ℤ) : ℤ := ∑ a ∈ range 256, F a * F (a - j)
variable {C X : ℤ → ℤ}
theorem Anti.sub (h : Anti C) (n : ℤ) : C (n - 256) = -C n := by have := h (n - 256); rw [sub_add_cancel] at this; omega
theorem Anti.acorr (h : Anti C) : Anti (acorr C) := fun j => by
  rw [Gram.acorr, Gram.acorr, ← sum_neg_distrib]
  exact sum_congr rfl fun a _ => by rw [show (a : ℤ) - (j + 256) = a - j - 256 by ring, h.sub]; ring
theorem acorr_at (h : Anti C) (s t : ℤ) : ∑ i ∈ range 256, C (i - s) * C (i - t) = acorr C (t - s) := by
  rw [acorr, ← sum_shift (h := fun a => C a * C (a - (t - s))) (fun n => by
    rw [h, show n + 256 - (t - s) = n - (t - s) + 256 by ring, h]; ring) (-s)]
  exact sum_congr rfl fun i _ => by congr 2 <;> ring
theorem acorr_neg (h : Anti C) (j : ℤ) : acorr C (-j) = acorr C j := by
  have a := acorr_at h j 0
  rw [zero_sub] at a
  rw [← a, acorr]
  exact sum_congr rfl fun i _ => by rw [sub_zero, mul_comm]
theorem acorr_mirror (h : Anti C) (j : ℤ) : acorr C (256 - j) = -acorr C j := by
  rw [show 256 - j = -j + 256 by ring, h.acorr, acorr_neg h]
theorem norm_full (hC : Anti C) (hX : Anti X) :
    ∑ i ∈ range 256, (∑ b ∈ range 256, C (i - b) * X b) ^ 2 = ∑ j ∈ range 256, acorr C j * acorr X j := by
  calc ∑ i ∈ range 256, (∑ b ∈ range 256, C (i - b) * X b) ^ 2
      = ∑ i ∈ range 256, ∑ b ∈ range 256, ∑ b' ∈ range 256, X b * X b' * (C (i - b) * C (i - b')) := by
        refine sum_congr rfl fun i _ => ?_
        rw [sq, sum_mul_sum]
        exact sum_congr rfl fun b _ => sum_congr rfl fun b' _ => by ring
    _ = ∑ b ∈ range 256, ∑ b' ∈ range 256, X b * X b' * acorr C (b' - b) := by
        rw [sum_comm]
        refine sum_congr rfl fun b _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun b' _ => by rw [← mul_sum, acorr_at hC]
    _ = ∑ b ∈ range 256, ∑ j ∈ range 256, acorr C j * (X b * X (b - -j)) := by
        refine sum_congr rfl fun b _ => ?_
        rw [← sum_shift (h := fun n => X b * X n * acorr C (n - b)) (fun n => by
          rw [hX, show n + 256 - b = n - b + 256 by ring, hC.acorr]; ring) b]
        exact sum_congr rfl fun j _ => by rw [add_sub_cancel_right, show (b : ℤ) - -j = j + b by ring]; ring
    _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ => by rw [← mul_sum, ← acorr, acorr_neg hX]
theorem norm_half (hC : Anti C) (hX : Anti X) : ∑ j ∈ range 256, acorr C j * acorr X j =
    (∑ j ∈ Ico (1 : ℕ) 128, acorr C j * acorr X j) * 2 + acorr C 0 * acorr X 0 := by
  have m : acorr C (128 : ℕ) = 0 := by have := acorr_mirror hC 128; norm_num at this ⊢; omega
  have r : ∑ j ∈ Ico (129 : ℕ) 256, acorr C j * acorr X j = ∑ j ∈ Ico (1 : ℕ) 128, acorr C j * acorr X j := by
    refine (sum_Ico_reflect (fun j : ℕ => acorr C j * acorr X j) 1 (m := 128) (n := 256) (by norm_num)).symm.trans
      (sum_congr rfl fun j hj => ?_)
    have := mem_Ico.1 hj
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat, acorr_mirror hC, acorr_mirror hX]; ring
  rw [range_eq_Ico, ← sum_Ico_consecutive _ (show 0 ≤ 1 by norm_num) (show 1 ≤ 256 by norm_num),
    ← sum_Ico_consecutive _ (show 1 ≤ 128 by norm_num) (show 128 ≤ 256 by norm_num),
    ← sum_Ico_consecutive _ (show 128 ≤ 129 by norm_num) (show 129 ≤ 256 by norm_num), r]
  simp only [Nat.Ico_succ_singleton, sum_singleton, m, Nat.cast_zero]; ring

/-- The coefficients f on all integers, with X^256 = -1. -/
def ext (f : ℕ → ℤ) (n : ℤ) : ℤ := if n / 256 % 2 = 0 then f (n % 256).toNat else -f (n % 256).toNat
theorem ext_anti (f : ℕ → ℤ) : Anti (ext f) := fun n => by
  unfold ext
  rw [show (n + 256) % 256 = n % 256 by omega]
  split_ifs <;> omega
/-- Entry b of row i of the product by f. -/
def rot (f : ℕ → ℤ) (i b : ℕ) : ℤ := if b ≤ i then f (i - b) else -f (256 + i - b)
theorem ext_sub (f : ℕ → ℤ) {i b : ℕ} (hi : i < 256) (hb : b < 256) : ext f (i - b) = rot f i b := by
  unfold ext rot
  by_cases h : b ≤ i
  · rw [if_pos (by omega), if_pos h]; congr 1; omega
  · rw [if_neg (by omega), if_neg h]; congr 2; omega
theorem ext_at (f : ℕ → ℤ) {i : ℕ} (hi : i < 256) : ext f i = f i := by
  unfold ext; rw [if_pos (by omega)]; congr 1; omega
/-- Coefficient j of f f*. -/
def corr (f : ℕ → ℤ) (j : ℕ) : ℤ := ∑ a ∈ range 256, f a * rot f a j
theorem acorr_ext (f : ℕ → ℤ) {j : ℕ} (hj : j < 256) : acorr (ext f) j = corr f j :=
  sum_congr rfl fun a ha => by rw [ext_at f (mem_range.1 ha), ext_sub f (mem_range.1 ha) hj]
theorem norm_eq (c x : ℕ → ℤ) : ∑ i ∈ range 256, (∑ b ∈ range 256, rot c i b * x b) ^ 2 =
    (∑ j ∈ Ico 1 128, corr c j * corr x j) * 2 + corr c 0 * corr x 0 := by
  have := (norm_full (ext_anti c) (ext_anti x)).trans (norm_half (ext_anti c) (ext_anti x))
  have a : ∑ j ∈ Ico (1 : ℕ) 128, acorr (ext c) j * acorr (ext x) j = ∑ j ∈ Ico 1 128, corr c j * corr x j :=
    sum_congr rfl fun j hj => by have := mem_Ico.1 hj; rw [acorr_ext c (by omega), acorr_ext x (by omega)]
  have b (f : ℕ → ℤ) : acorr (ext f) 0 = corr f 0 := acorr_ext f (j := 0) (by norm_num)
  rw [← a, ← b, ← b, ← this]
  refine sum_congr rfl fun i hi => congrArg (· ^ 2) (sum_congr rfl fun b hb => ?_)
  rw [ext_sub c (mem_range.1 hi) (mem_range.1 hb), ext_at x (mem_range.1 hb)]
theorem corr_le {f : ℕ → ℤ} {B : ℕ} (hf : ∀ i < 256, |f i| ≤ B) {j : ℕ} (hj : j < 256) : |corr f j| ≤ 256 * B * B := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ ((B : ℤ) * B) fun a ha => ?_).trans (by simp [mul_assoc]))
  have ha := mem_range.1 ha
  rw [abs_mul]
  refine mul_le_mul (hf a ha) ?_ (abs_nonneg _) (by positivity)
  unfold rot; split_ifs
  · exact hf _ (by omega)
  · rw [abs_neg]; exact hf _ (by omega)

/-- The sums over the polynomials from number a on and below a + n. -/
def gram (X : ℕ → ℤ) (a n j : ℕ) : ℤ := ∑ l ∈ range n, corr (fun i => X (256 * (a + l) + i)) j
theorem sum_blocks (f : ℕ → ℤ) (n : ℕ) : ∑ p ∈ range (256 * n), f p = ∑ l ∈ range n, ∑ i ∈ range 256, f (256 * l + i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ _ n]
theorem times_norm (z : Fips204.R) (X : ℕ → ℤ) (a n : ℕ) : ∑ p ∈ range (256 * n), times z X (256 * a + p) ^ 2 =
    (∑ j ∈ Ico 1 128, auto z j * gram X a n j) * 2 + auto z 0 * gram X a n 0 := by
  have e (l : ℕ) : ∑ i ∈ range 256, times z X (256 * a + (256 * l + i)) ^ 2 =
      (∑ j ∈ Ico 1 128, auto z j * corr (fun i => X (256 * (a + l) + i)) j) * 2 + auto z 0 * corr (fun i => X (256 * (a + l) + i)) 0 := by
    refine Eq.trans (sum_congr rfl fun i hi => ?_) (norm_eq (co z) _)
    have := mem_range.1 hi
    rw [times, show (256 * a + (256 * l + i)) % 256 = i by omega, show (256 * a + (256 * l + i)) / 256 = a + l by omega]; rfl
  rw [sum_blocks, sum_congr rfl fun l _ => e l, sum_add_distrib, ← sum_mul, ← mul_sum, sum_comm]
  simp only [gram, mul_sum]
theorem gram_le {X : ℕ → ℤ} {a n B j : ℕ} (h : ∀ p < 256 * n, |X (256 * a + p)| ≤ B) (hj : j < 256) :
    |gram X a n j| ≤ n * (256 * B * B) := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (256 * (B : ℤ) * B) fun l hl => corr_le (fun i hi => ?_) hj).trans (by simp))
  have := mem_range.1 hl
  have := h (256 * l + i) (by omega)
  rwa [show 256 * a + (256 * l + i) = 256 * (a + l) + i by ring] at this
end Refine.RimeCapped.Gram
