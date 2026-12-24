import Rime.Proof.Lemmas.Sampler.Analysis5
import Rime.Proof.Lemmas.Sampler.Analysis6

open scoped BigOperators

set_option exponentiation.threshold 400

namespace Rime.Lemmas.Sampler.Analysis

variable {num den : ℕ}

def cg (g : ℕ) : ℝ := if g = 0 then 1 else 2

theorem J0.le_G_of_le_Gc (h : J0 num den) {g : ℕ} (hg : g ≤ Gc num den) : (g : ℝ) ^ 2 ≤ 144 * Vr num den := by
  have hg' : g ≤ Nat.sqrt (144 * num / den) := hg.trans (min_le_left _ _)
  have h1 : g ^ 2 ≤ 144 * num / den := by rw [sq]; exact Nat.le_sqrt.1 hg'
  have h2 : ((144 * num / den : ℕ) : ℝ) ≤ ((144 * num : ℕ) : ℝ) / den := Nat.cast_div_le
  have h3 : ((g ^ 2 : ℕ) : ℝ) ≤ ((144 * num / den : ℕ) : ℝ) := by exact_mod_cast h1
  unfold Vr; push_cast at h2 h3 ⊢
  calc (g : ℝ) ^ 2 ≤ 144 * num / den := h3.trans h2
    _ = 144 * (num / den) := by ring

theorem pJ_eq {g : ℕ} (hg : g < 256) :
    pJ num den g = if g ≤ Gc num den then EJ num den g * (if g = 0 then 1 else 2) else 0 := by
  unfold pJ pg EJ Gc
  congr 1
  apply propext
  constructor
  · intro h; exact le_min h (by omega)
  · intro h; exact h.trans (min_le_left _ _)

theorem Gc_le : Gc num den ≤ 255 := min_le_right _ _

theorem SJ_eq : (SJ num den : ℝ) = ∑ g ∈ Finset.range (Gc num den + 1), cg g * EJ num den g := by
  unfold SJ
  push_cast
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (by have := @Gc_le num den; omega : Gc num den + 1 ≤ 256))]
  · refine Finset.sum_congr rfl fun g hg => ?_
    rw [Finset.mem_range] at hg
    rw [pJ_eq (by have := @Gc_le num den; omega), if_pos (by omega)]
    unfold cg; split_ifs <;> push_cast <;> ring
  · intro g hg hgn
    rw [Finset.mem_range] at hg hgn
    rw [pJ_eq hg, if_neg (by omega)]; simp

noncomputable def Scut (num den : ℕ) : ℝ := ∑ y ∈ Finset.Icc (-(Gc num den : ℤ)) (Gc num den), gau (Vr num den) y

theorem Scut_eq : Scut num den = ∑ g ∈ Finset.range (Gc num den + 1), cg g * gau (Vr num den) g := by
  unfold Scut
  rw [sum_Icc_even (fun y : ℤ => gau (Vr num den) y) (fun y => by push_cast; exact gau_neg _ _)]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  simp only [cg, if_true, one_mul, Nat.cast_zero, Int.cast_zero]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr (by ext g; simp) fun g hg => ?_
  rw [if_neg (by simp at hg; omega)]; push_cast; rfl

theorem Scut_ge_one : 1 ≤ Scut num den := by
  rw [Scut_eq, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have h0 : cg 0 = 1 := by simp [cg]
  have : gau (Vr num den) ((0 : ℕ) : ℝ) = 1 := by unfold gau; simp
  rw [h0, this, one_mul]
  have : 0 ≤ ∑ g ∈ Finset.Ico (0 + 1) (Gc num den + 1), cg g * gau (Vr num den) g :=
    Finset.sum_nonneg fun g _ => mul_nonneg (by unfold cg; split_ifs <;> norm_num) (gau_pos _ _).le
  linarith

theorem J0.S_close (h : J0 num den) : |(SJ num den : ℝ) - 2 ^ 256 * Scut num den| ≤ 2 ^ 129 * Scut num den := by
  rw [SJ_eq, Scut_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g hg => ?_)
  rw [Finset.mem_range] at hg
  have hc : 0 ≤ cg g := by unfold cg; split_ifs <;> norm_num
  have he := h.e_close (k := g) (h.le_G_of_le_Gc (by omega))
  rw [show cg g * (EJ num den g : ℝ) - 2 ^ 256 * (cg g * gau (Vr num den) g) =
    cg g * ((EJ num den g : ℝ) - 2 ^ 256 * gau (Vr num den) g) by ring, abs_mul, abs_of_nonneg hc]
  calc cg g * |(EJ num den g : ℝ) - 2 ^ 256 * gau (Vr num den) g| ≤ cg g * (2 ^ 129 * gau (Vr num den) g) := by
        gcongr; exact he
    _ = 2 ^ 129 * (cg g * gau (Vr num den) g) := by ring

theorem ratio_bounds {E S e Sc : ℝ} (he : 0 < e) (hSc : 0 < Sc)
    (hE : |E - 2 ^ 256 * e| ≤ 2 ^ 129 * e) (hS : |S - 2 ^ 256 * Sc| ≤ 2 ^ 129 * Sc) :
    E / S ≤ e / Sc * (1 + 1 / 2 ^ 125) ∧ e / Sc * (1 - 1 / 2 ^ 125) ≤ E / S := by
  rw [abs_le] at hE hS
  have hS0 : 0 < S := by nlinarith
  constructor
  · rw [div_le_iff₀ hS0]
    have : E ≤ 2 ^ 256 * e + 2 ^ 129 * e := by linarith
    have h2 : e / Sc * (1 + 1 / 2 ^ 125) * S ≥ e / Sc * (1 + 1 / 2 ^ 125) * (2 ^ 256 * Sc - 2 ^ 129 * Sc) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : e / Sc * (1 + 1 / 2 ^ 125) * (2 ^ 256 * Sc - 2 ^ 129 * Sc) = e * (1 + 1 / 2 ^ 125) * (2 ^ 256 - 2 ^ 129) := by
      field_simp
    have h4 : e * (2 ^ 256 + 2 ^ 129) ≤ e * (1 + 1 / 2 ^ 125) * (2 ^ 256 - 2 ^ 129) := by
      rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ he.le; norm_num
    nlinarith
  · rw [le_div_iff₀ hS0]
    have : 2 ^ 256 * e - 2 ^ 129 * e ≤ E := by linarith
    have h2 : e / Sc * (1 - 1 / 2 ^ 125) * S ≤ e / Sc * (1 - 1 / 2 ^ 125) * (2 ^ 256 * Sc + 2 ^ 129 * Sc) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by apply mul_nonneg (by positivity); norm_num)
    have h3 : e / Sc * (1 - 1 / 2 ^ 125) * (2 ^ 256 * Sc + 2 ^ 129 * Sc) = e * (1 - 1 / 2 ^ 125) * (2 ^ 256 + 2 ^ 129) := by
      field_simp
    have h4 : e * (1 - 1 / 2 ^ 125) * (2 ^ 256 + 2 ^ 129) ≤ e * (2 ^ 256 - 2 ^ 129) := by
      rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ he.le; norm_num
    nlinarith

end Rime.Lemmas.Sampler.Analysis
