import Graupel.Proof.HeadCoverRun
import Graupel.Proof.HeadSpec
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Head.Cov
open Real

theorem between {lo : ℕ} {B : ℝ} (h : ∀ j : ℕ, lo ≤ j → j ≤ 1025 → |unitTransform (π * j / 1024)| ≤ B) (s : ℝ) (h1 : lo ≤ s)
    (h2 : s ≤ 1024) : |unitTransform (π * s / 1024)| ≤ B + 96 / 10000 := by
  have s0 : 0 ≤ s := (Nat.cast_nonneg lo).trans h1
  have f1 : lo ≤ ⌊s⌋₊ := Nat.le_floor h1
  have f2 : ⌊s⌋₊ ≤ 1024 := Nat.floor_le_of_le (by exact_mod_cast h2)
  have := psi_chord _ _ (s - ⌊s⌋₊) B (sub_nonneg.2 (Nat.floor_le s0)) (by linarith [Nat.lt_floor_add_one s])
    (h _ f1 (by omega)) (h (⌊s⌋₊ + 1) (by omega) (by omega))
  push_cast at this
  rw [show (1 - (s - ⌊s⌋₊)) * (π * ⌊s⌋₊ / 1024) + (s - ⌊s⌋₊) * (π * (⌊s⌋₊ + 1) / 1024) = π * s / 1024 by ring,
    show π * (⌊s⌋₊ + 1) / 1024 - π * ⌊s⌋₊ / 1024 = π / 1024 by ring] at this
  refine this.trans ?_
  nlinarith [pi_lt_d4, pi_pos]
theorem away {lo : ℕ} {B : ℝ} (h : ∀ j : ℕ, lo ≤ j → j ≤ 1025 → |unitTransform (π * j / 1024)| ≤ B) (c k : ℕ) (n : ℤ)
    (h1 : lo * 349707832321 ≤ 2048 * (c * k - n * 349707832321 : ℤ))
    (h2 : 2048 * (c * k - n * 349707832321 : ℤ) + lo * 349707832321 ≤ 2048 * 349707832321) :
    |unitTransform (c * angleOf k)| ≤ B + 96 / 10000 := by
  have e : c * angleOf k = π * (2048 * (c * k - n * 349707832321) / 349707832321) / 1024 + n * (2 * π) := by
    rw [angleOf, show ((P4 : ℕ) : ℝ) = 349707832321 by norm_num [P4]]; ring
  have g1 : (lo : ℝ) * 349707832321 ≤ 2048 * (c * k - n * 349707832321) := by exact_mod_cast h1
  have g2 : (2048 : ℝ) * (c * k - n * 349707832321) + lo * 349707832321 ≤ 2048 * 349707832321 := by exact_mod_cast h2
  rw [e, psi_per]
  generalize (2048 : ℝ) * (c * k - n * 349707832321) = u at g1 g2
  rcases le_total (u / 349707832321) 1024 with a | a
  · exact between h _ (by linarith) a
  · rw [← psi_neg, ← psi_per _ 1, show -(π * (u / 349707832321) / 1024) + (1 : ℤ) * (2 * π) =
      π * (2048 - u / 349707832321) / 1024 by push_cast; ring]
    exact between h _ (by linarith) (by linarith)

def covers (c j : ℕ) : Bool := 7 * 385727 + 4 * c ≤ 2048 * (c * j % 385727) && 2048 * (c * j % 385727) + 4 * c ≤ 2041 * 385727
theorem windows : ∀ i < 1318, (covers 300 (i + 1) || covers 90000 (i + 1)) &&
    (covers 300 (385726 - i) || covers 90000 (385726 - i)) := by decide +kernel
theorem covered (j : ℕ) (h1 : 0 < j) (h2 : j < 385727) : covers 1 j ∨ covers 300 j ∨ covers 90000 j := by
  rcases lt_or_ge j 1319 with a | a
  · have := windows (j - 1) (by omega)
    rw [Nat.sub_add_cancel h1, Bool.and_eq_true] at this; exact .inr (Bool.or_eq_true _ _ ▸ this.1)
  rcases lt_or_ge 384408 j with b | b
  · have := windows (385726 - j) (by omega)
    rw [show 385726 - (385726 - j) = j by omega, Bool.and_eq_true] at this; exact .inr (Bool.or_eq_true _ _ ▸ this.2)
  · left; simp only [covers, Bool.and_eq_true, decide_eq_true_eq]; omega
theorem small {c j k : ℕ} (hc : c = 1 ∨ c = 300 ∨ c = 90000) (h : covers c j)
    (h1 : 2048 * (385727 * k - j * 349707832321 : ℤ) < 4 * 349707832321)
    (h2 : -(4 * 349707832321) < 2048 * (385727 * k - j * 349707832321 : ℤ)) : |unitTransform (c * angleOf k)| ^ 40 ≤ 1 / 2 ^ 85 := by
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
  have := away grid_far c k (c * j / 385727 : ℕ) (by rcases hc with rfl | rfl | rfl <;> omega)
    (by rcases hc with rfl | rfl | rfl <;> omega)
  exact (pow_le_pow_left₀ (abs_nonneg _) this 40).trans (by norm_num)
theorem prod_le {a b c d B : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (h : a ≤ B ∨ b ≤ B ∨ c ≤ B ∨ d ≤ B) : a * b * c * d ≤ B := by
  have ab := mul_le_one₀ ha.2 hb.1 hb.2
  have cd := mul_le_one₀ hc.2 hd.1 hd.2
  have e : a * b * c * d = a * b * (c * d) := by ring
  have l := mul_le_of_le_one_right (mul_nonneg ha.1 hb.1) cd
  have r := mul_le_of_le_one_left (mul_nonneg hc.1 hd.1) ab
  rcases h with h | h | h | h
  · linarith [mul_le_of_le_one_right ha.1 hb.2]
  · linarith [mul_le_of_le_one_left hb.1 ha.2]
  · linarith [mul_le_of_le_one_right hc.1 hd.2]
  · linarith [mul_le_of_le_one_left hd.1 hc.2]
theorem psi_pow (x : ℝ) (n : ℕ) : |unitTransform x| ^ n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by positivity, pow_le_one₀ (abs_nonneg _) (psi_abs x)⟩
end Graupel.Proof.Head.Cov

namespace Graupel.Proof.Head
open Graupel.Proof.Head.Cov
theorem cover : Cover := by
  intro k h1 h2
  have h3 : k + 1770 < 349707832321 := h2
  simp only [smoothingTransform, abs_mul, abs_pow]
  refine prod_le (psi_pow ..) (psi_pow ..) (psi_pow ..) (psi_pow ..) ?_
  by_cases far : 4 * 349707832321 ≤ 2048 * (385727 * k % 349707832321) ∧
      2048 * (385727 * k % 349707832321) ≤ 2044 * 349707832321
  · have := away grid_near 385727 k (385727 * k / 349707832321 : ℕ) (by omega) (by omega)
    exact .inr (.inr (.inr ((pow_le_pow_left₀ (abs_nonneg _) this 99).trans (by norm_num))))
  · obtain ⟨j, j1, j2⟩ : ∃ j : ℕ, 2048 * (385727 * k - j * 349707832321 : ℤ) < 4 * 349707832321 ∧
        -(4 * 349707832321) < 2048 * (385727 * k - j * 349707832321 : ℤ) := by
      rcases not_and_or.1 far with a | a
      · exact ⟨385727 * k / 349707832321, by omega, by omega⟩
      · exact ⟨385727 * k / 349707832321 + 1, by omega, by omega⟩
    rcases covered j (by omega) (by omega) with c | c | c
    · exact .inl (by simpa using small (by simp) c j1 j2)
    · exact .inr (.inl (small (by simp) c j1 j2))
    · exact .inr (.inr (.inl (small (by simp) c j1 j2)))
end Graupel.Proof.Head
