import Mathlib

open scoped BigOperators

namespace Rime.Lemmas.Sampler.Analysis

noncomputable def gau (V : ℝ) (y : ℝ) : ℝ := Real.exp (-y ^ 2 / (2 * V))

theorem gau_pos (V y : ℝ) : 0 < gau V y := Real.exp_pos _

theorem gau_neg (V y : ℝ) : gau V (-y) = gau V y := by unfold gau; rw [neg_sq]

theorem exp_neg_half_le : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
  have h := Real.add_one_le_exp (1 / 2 : ℝ)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

theorem gau_step {V : ℝ} (hV : 0 < V) {M : ℝ} (hM : V ≤ 2 * M) (n : ℕ) :
    gau V (M + (n + 1)) ≤ gau V (M + n) * Real.exp (-(1 / 2 : ℝ)) := by
  unfold gau
  rw [← Real.exp_add, Real.exp_le_exp, div_add' _ _ _ (by positivity), div_le_div_iff_of_pos_right (by positivity)]
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

theorem tail_le {V : ℝ} (hV : 0 < V) {M : ℝ} (hM : V ≤ 2 * M) :
    Summable (fun n : ℕ => gau V (M + n)) ∧ ∑' n : ℕ, gau V (M + n) ≤ 3 * gau V M := by
  set r := Real.exp (-(1 / 2 : ℝ))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by have := exp_neg_half_le; linarith
  have hb : ∀ n : ℕ, gau V (M + n) ≤ gau V M * r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := gau_step hV hM n
      push_cast
      calc gau V (M + (n + 1)) ≤ gau V (M + n) * r := this
        _ ≤ gau V M * r ^ n * r := by gcongr
        _ = gau V M * r ^ (n + 1) := by ring
  have hs : Summable (fun n : ℕ => gau V M * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hsum : Summable (fun n : ℕ => gau V (M + n)) :=
    Summable.of_nonneg_of_le (fun n => (gau_pos V _).le) hb hs
  refine ⟨hsum, ?_⟩
  calc ∑' n : ℕ, gau V (M + n) ≤ ∑' n : ℕ, gau V M * r ^ n := hsum.tsum_le_tsum hb hs
    _ = gau V M * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    _ ≤ gau V M * 3 := by
        apply mul_le_mul_of_nonneg_left _ (gau_pos V M).le
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        have := exp_neg_half_le; linarith
    _ = 3 * gau V M := by ring

theorem gau_summable_nat {V : ℝ} (hV : 0 < V) : Summable (fun n : ℕ => gau V n) := by
  obtain ⟨M, hM⟩ := exists_nat_ge V
  have h := (tail_le hV (M := (M : ℝ)) (by have : (0 : ℝ) ≤ M := M.cast_nonneg; linarith)).1
  have h' : Summable (fun n : ℕ => gau V ((n + M : ℕ) : ℝ)) := by
    refine h.congr fun n => ?_; push_cast; ring_nf
  exact (summable_nat_add_iff M).1 h'

theorem gau_summable {V : ℝ} (hV : 0 < V) : Summable (fun y : ℤ => gau V y) := by
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using gau_summable_nat hV
  · simpa [gau_neg] using gau_summable_nat hV

theorem tsum_ge_eq (f : ℤ → ℝ) (M : ℕ) :
    ∑' y : ℤ, (if (M : ℤ) ≤ y then f y else 0) = ∑' n : ℕ, f ((M : ℤ) + n) := by
  have hinj : Function.Injective (fun n : ℕ => (M : ℤ) + n) := fun a b h => by simpa using h
  rw [← hinj.tsum_eq]
  · exact tsum_congr fun n => if_pos (by simp)
  · intro y hy
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hy
    exact ⟨(y - M).toNat, by simp; omega⟩

theorem tsum_le_eq (f : ℤ → ℝ) (M : ℕ) :
    ∑' y : ℤ, (if y ≤ -(M : ℤ) then f y else 0) = ∑' n : ℕ, f (-((M : ℤ) + n)) := by
  have hinj : Function.Injective (fun n : ℕ => -((M : ℤ) + n)) := fun a b h => by simpa using h
  rw [← hinj.tsum_eq]
  · exact tsum_congr fun n => if_pos (by simp)
  · intro y hy
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hy
    exact ⟨(-y - M).toNat, by simp; omega⟩

theorem Z_split {V : ℝ} (hV : 0 < V) (G : ℕ) (hM : V ≤ 2 * ((G : ℝ) + 1)) :
    ∃ T : ℝ, 0 ≤ T ∧ T ≤ 6 * gau V ((G : ℝ) + 1) ∧
      ∑' y : ℤ, gau V y = ∑ y ∈ Finset.Icc (-(G : ℤ)) G, gau V y + T := by
  classical
  have hs := gau_summable hV
  set W := Finset.Icc (-(G : ℤ)) G
  refine ⟨∑' y : ℤ, (if y ∈ W then 0 else gau V y), tsum_nonneg fun y => by split_ifs <;> simp [(gau_pos V _).le], ?_, ?_⟩
  · have ht := tail_le hV (M := (G : ℝ) + 1) hM
    have hpt : ∀ y : ℤ, (if y ∈ W then 0 else gau V y) ≤
        (if ((G + 1 : ℕ) : ℤ) ≤ y then gau V y else 0) + (if y ≤ -((G + 1 : ℕ) : ℤ) then gau V y else 0) := by
      intro y
      by_cases hy : y ∈ W
      · rw [if_pos hy]
        have := (gau_pos V y).le
        split_ifs <;> linarith
      · rw [if_neg hy]
        simp only [W, Finset.mem_Icc, not_and_or, not_le] at hy
        have := (gau_pos V y).le
        rcases hy with h | h
        · rw [if_neg (by push_cast; omega), if_pos (by push_cast; omega)]; simp
        · rw [if_pos (by push_cast; omega)]; split_ifs <;> linarith
    have hs1 : Summable (fun y : ℤ => if y ∈ W then 0 else gau V y) :=
      Summable.of_nonneg_of_le (fun y => by split_ifs <;> simp [(gau_pos V _).le]) (fun y => by
        split_ifs <;> simp [(gau_pos V _).le]) hs
    have hs2 : Summable (fun y : ℤ => (if ((G + 1 : ℕ) : ℤ) ≤ y then gau V y else 0)) :=
      Summable.of_nonneg_of_le (fun y => by split_ifs <;> simp [(gau_pos V _).le]) (fun y => by
        split_ifs <;> simp [(gau_pos V _).le]) hs
    have hs3 : Summable (fun y : ℤ => (if y ≤ -((G + 1 : ℕ) : ℤ) then gau V y else 0)) :=
      Summable.of_nonneg_of_le (fun y => by split_ifs <;> simp [(gau_pos V _).le]) (fun y => by
        split_ifs <;> simp [(gau_pos V _).le]) hs
    calc ∑' y : ℤ, (if y ∈ W then 0 else gau V y)
        ≤ ∑' y : ℤ, ((if ((G + 1 : ℕ) : ℤ) ≤ y then gau V y else 0) + (if y ≤ -((G + 1 : ℕ) : ℤ) then gau V y else 0)) :=
          hs1.tsum_le_tsum hpt (hs2.add hs3)
      _ = ∑' n : ℕ, gau V (((G + 1 : ℕ) : ℤ) + n : ℤ) + ∑' n : ℕ, gau V (-(((G + 1 : ℕ) : ℤ) + n) : ℤ) := by
          rw [hs2.tsum_add hs3, tsum_ge_eq (fun y : ℤ => gau V y), tsum_le_eq (fun y : ℤ => gau V y)]
      _ = 2 * ∑' n : ℕ, gau V ((G : ℝ) + 1 + n) := by
          simp only [Int.cast_neg, gau_neg]; push_cast; ring
      _ ≤ 2 * (3 * gau V ((G : ℝ) + 1)) := by linarith [ht.2]
      _ = 6 * gau V ((G : ℝ) + 1) := by ring
  · rw [← hs.sum_add_tsum_compl (s := W), tsum_subtype ((↑W : Set ℤ)ᶜ) (fun y : ℤ => gau V (y : ℝ))]
    congr 1
    refine tsum_congr fun y => ?_
    simp only [Set.indicator, Set.mem_compl_iff, Finset.mem_coe]
    split_ifs <;> rfl

end Rime.Lemmas.Sampler.Analysis
