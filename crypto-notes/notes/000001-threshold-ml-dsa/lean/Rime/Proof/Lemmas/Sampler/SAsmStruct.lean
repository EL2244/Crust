import Rime.Proof.Lemmas.Sampler.SAsmDefs

open scoped BigOperators

namespace Rime.Lemmas.Sampler.S.Asm
open Rime.Lemmas.Sampler

theorem sum_range_getD (l : List ℤ) : ∑ k ∈ Finset.range l.length, l.getD k 0 = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih]; ring

theorem nu_zero_of_cut (num den : ℕ) (hFix : FixAt num den)
    (h5 : ∀ k < 256, inCut num den (jj num den) k = true ↔ k ≤ cutN num den)
    (k : ℕ) (hk1 : cutN num den < k) (hk2 : k < 256) : nu num den k = 0 := by
  have hk0 : 1 ≤ k := by omega
  have hp : (pList num den (ladder num den)).getD k 0 = 0 := by
    have hf : inCut num den (ladder num den).length k = false := by
      have := (h5 k hk2).not.2 (by omega)
      simpa [jj] using this
    exact (hFix.2 k hk2).2 hf
  unfold nu
  have hW : (weights num den).getD k 0 = Int.fdiv ((pList num den (ladder num den)).getD k 0 * 2 ^ 104)
      (pList num den (ladder num den)).sum := by
    unfold weights weightsOf
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [List.getD_cons_succ]
    rw [getD_map_zero _ (by simp)]
    cases hc : pList num den (ladder num den) with
    | nil => simp
    | cons a r => simp [List.drop_one]
  rw [hW, hp]; simp

theorem pv_cut (num den : ℕ) (hden : 0 < den) (hW : WeightsOK (weights num den)) (hFix : FixAt num den)
    (h5 : ∀ k < 256, inCut num den (jj num den) k = true ↔ k ≤ cutN num den) (y : ℤ) :
    PV (blk num den) y = ∑ g ∈ Finset.Icc (-(cutN num den : ℤ)) (cutN num den),
      wc num den g * Kz (ladder num den) (y - 2 ^ (ladder num den).length * g) := by
  rw [pv_cells num den hden hW y]
  have hc : cutN num den ≤ 255 := min_le_left _ _
  symm
  apply Finset.sum_subset
  · intro g hg; simp only [Finset.mem_Icc] at hg ⊢; omega
  · intro g hg hng
    simp only [Finset.mem_Icc, not_and_or, not_le] at hg hng
    have hg0 : g ≠ 0 := by omega
    have hz : nu num den g.natAbs = 0 := nu_zero_of_cut num den hFix h5 _ (by omega) (by omega)
    simp [wc, hg0, hz]

theorem wc_sum (num den : ℕ) (hW : WeightsOK (weights num den)) (hFix : FixAt num den)
    (h5 : ∀ k < 256, inCut num den (jj num den) k = true ↔ k ≤ cutN num den) :
    ∑ g ∈ Finset.Icc (-(cutN num den : ℤ)) (cutN num den), wc num den g = 1 := by
  have hc : cutN num den ≤ 255 := min_le_left _ _
  rw [sum_Icc_sym]
  have h1 : wc num den 0 + ∑ k ∈ Finset.range (cutN num den), (wc num den ((k : ℤ) + 1) + wc num den (-((k : ℤ) + 1)))
      = ∑ k ∈ Finset.range (cutN num den + 1), nu num den k := by
    rw [Finset.sum_range_succ']
    have hw0 : wc num den 0 = nu num den 0 := by simp [wc]
    rw [hw0, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have a1 : wc num den ((k : ℤ) + 1) = nu num den (k + 1) / 2 := by
      unfold wc; rw [if_neg (by omega)]; congr 2
    have a2 : wc num den (-((k : ℤ) + 1)) = nu num den (k + 1) / 2 := by
      unfold wc; rw [if_neg (by omega)]; congr 2
    rw [a1, a2]; ring
  rw [h1]
  have h2 : ∑ k ∈ Finset.range (cutN num den + 1), nu num den k = ∑ k ∈ Finset.range 256, nu num den k := by
    apply Finset.sum_subset
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    · intro k hk hnk
      simp only [Finset.mem_range, not_lt] at hk hnk
      exact nu_zero_of_cut num den hFix h5 k (by omega) hk
  rw [h2]
  obtain ⟨hlen, -, hsum⟩ := hW
  unfold nu
  rw [← Finset.sum_div, ← Int.cast_sum, ← hlen, sum_range_getD, hsum]
  norm_num

theorem kz_cell_win (m : List ℕ) (hm : 2 ∣ m.getD 0 0) (c B : ℤ) (hh : 0 ≤ half m) (hB : B = 2 ^ m.length * c + half m)
    (g : ℤ) (hg : g ∈ Finset.Icc (-c) c) :
    ∑ y ∈ Finset.Icc (-B) B, Kz m (y - 2 ^ m.length * g) = 1 := by
  apply kz_win m hm
  intro y hy
  simp only [Finset.mem_Icc] at hg hy ⊢
  have hp : (0 : ℤ) < 2 ^ m.length := by positivity
  have h1 : 2 ^ m.length * g ≤ 2 ^ m.length * c := mul_le_mul_of_nonneg_left hg.2 hp.le
  have h2 : 2 ^ m.length * (-c) ≤ 2 ^ m.length * g := mul_le_mul_of_nonneg_left hg.1 hp.le
  constructor <;> nlinarith

theorem kz_cell_out (m : List ℕ) (hm : 2 ∣ m.getD 0 0) (c B : ℤ) (hB : B = 2 ^ m.length * c + half m)
    (g : ℤ) (hg : g ∈ Finset.Icc (-c) c) (y : ℤ) (hy : y ∉ Finset.Icc (-B) B) :
    Kz m (y - 2 ^ m.length * g) = 0 := by
  apply kz_out m hm
  simp only [Finset.mem_Icc, not_and_or, not_le] at hg hy
  have hp : (0 : ℤ) < 2 ^ m.length := by positivity
  have h1 : 2 ^ m.length * g ≤ 2 ^ m.length * c := mul_le_mul_of_nonneg_left hg.2 hp.le
  have h2 : 2 ^ m.length * (-c) ≤ 2 ^ m.length * g := mul_le_mul_of_nonneg_left hg.1 hp.le
  rw [lt_abs]
  rcases hy with hy | hy
  · right; linarith
  · left; linarith

theorem po_win (num den : ℕ) (hm : 2 ∣ (ladder num den).getD 0 0) (c : ℕ) (B : ℤ)
    (hB : B = 2 ^ (ladder num den).length * (c : ℤ) + half (ladder num den))
    (hh : 2 * (half (ladder num den) : ℝ) ≤ 10.2 * 2 ^ (ladder num den).length)
    (y : ℤ) (hy : y ∈ Finset.Icc (-B) B) :
    Po (ladder num den) (VV num den) y = ∑ g ∈ Finset.Icc (-((c : ℤ) + 11)) ((c : ℤ) + 11),
      FF num den g * Kz (ladder num den) (y - 2 ^ (ladder num den).length * g) := by
  have hG : |y| + half (ladder num den) ≤ 2 ^ (ladder num den).length * ((c + 11 : ℕ) : ℤ) := by
    simp only [Finset.mem_Icc] at hy
    have h2h : 2 * half (ladder num den) ≤ 11 * 2 ^ (ladder num den).length := by
      have hp : (0 : ℝ) < 2 ^ (ladder num den).length := by positivity
      have : ((2 * half (ladder num den) : ℤ) : ℝ) ≤ ((11 * 2 ^ (ladder num den).length : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    have hy' : |y| ≤ B := abs_le.2 ⟨by linarith, hy.2⟩
    have e : 2 ^ (ladder num den).length * ((c + 11 : ℕ) : ℤ) = 2 ^ (ladder num den).length * (c : ℤ) +
        11 * 2 ^ (ladder num den).length := by push_cast; ring
    rw [e]; rw [hB] at hy'; linarith
  rw [po_cells (ladder num den) hm (VV num den) y (c + 11) hG]
  push_cast
  rfl

end Rime.Lemmas.Sampler.S.Asm
