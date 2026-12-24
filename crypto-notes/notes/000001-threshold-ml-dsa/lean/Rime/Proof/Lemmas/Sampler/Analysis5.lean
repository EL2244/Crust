import Rime.Proof.Lemmas.Sampler.Analysis4
import Rime.Proof.Lemmas.Sampler.Facts

open scoped BigOperators

set_option exponentiation.threshold 400

namespace Rime.Lemmas.Sampler.Analysis

variable {num den : ℕ}

def Gc (num den : ℕ) : ℕ := min (Nat.sqrt (144 * num / den)) 255

noncomputable def pJ (num den g : ℕ) : ℤ :=
  pg (qJ num den) (mulF (qJ num den) (qJ num den)) (Nat.sqrt (144 * num / den)) g

noncomputable def EJ (num den k : ℕ) : ℤ := (ea (qJ num den) (mulF (qJ num den) (qJ num den)) k).1

theorem J0.pList_eq (h : J0 num den) : pList num den [] = (List.range 256).map (pJ num den) :=
  pList_nil num den h.den_pos

noncomputable def SJ (num den : ℕ) : ℤ := ∑ g ∈ Finset.range 256, pJ num den g

theorem J0.pList_sum (h : J0 num den) : (pList num den []).sum = SJ num den := by
  rw [h.pList_eq, SJ, ← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]

noncomputable def fJ (num den g : ℕ) : ℤ := Int.fdiv (pJ num den g * 2 ^ 104) (SJ num den)

theorem range'_toFinset : (List.range' 1 255).toFinset = Finset.Ico 1 256 := by
  ext g; rw [List.mem_toFinset, List.mem_range'_1, Finset.mem_Ico]

theorem J0.weights_eq (h : J0 num den) :
    weights num den = (2 ^ 104 - ∑ g ∈ Finset.Ico 1 256, fJ num den g) :: (List.range' 1 255).map (fJ num den) := by
  unfold weights
  rw [ladder_nil h.hi]
  unfold weightsOf
  simp only
  rw [h.pList_sum, h.pList_eq]
  have hr : List.range 256 = 0 :: List.range' 1 255 := by
    rw [List.range_eq_range', show (256 : ℕ) = 255 + 1 from rfl, List.range'_succ]
  rw [hr, List.map_cons, List.drop_one, List.tail_cons, List.map_map,
    show ((fun x => Int.fdiv (x * 2 ^ 104) (SJ num den)) ∘ pJ num den) = fJ num den from rfl]
  have hs : ((List.range' 1 255).map (fJ num den)).sum = ∑ g ∈ Finset.Ico 1 256, fJ num den g := by
    rw [← List.sum_toFinset _ (List.nodup_range' (s := 1) (n := 255)), range'_toFinset]
  rw [hs]

theorem J0.E_nonneg (h : J0 num den) (k : ℕ) : 0 ≤ EJ num den k :=
  (ea_bounds (le_of_lt h.q_pos) h.q_le k).2.2.2.1

theorem J0.pJ_nonneg (h : J0 num den) (g : ℕ) : 0 ≤ pJ num den g := by
  unfold pJ pg
  have := h.E_nonneg g
  unfold EJ at this
  split_ifs <;> nlinarith

theorem pJ_zero : pJ num den 0 = one := by
  unfold pJ pg; simp [ea]

theorem J0.S_pos (h : J0 num den) : 0 < SJ num den := by
  unfold SJ
  have : pJ num den 0 ≤ ∑ g ∈ Finset.range 256, pJ num den g :=
    Finset.single_le_sum (fun g _ => h.pJ_nonneg g) (by simp)
  rw [pJ_zero] at this
  unfold one at this; linarith [show (0 : ℤ) < 2 ^ 256 by positivity]

theorem J0.fJ_nonneg (h : J0 num den) (g : ℕ) : 0 ≤ fJ num den g := by
  unfold fJ; rw [fdiv_eq h.S_pos]
  exact Int.ediv_nonneg (mul_nonneg (h.pJ_nonneg g) (by positivity)) h.S_pos.le

theorem J0.fJ_sum_le (h : J0 num den) : ∑ g ∈ Finset.Ico 1 256, fJ num den g ≤ 2 ^ 104 := by
  have hS := h.S_pos
  have key : ∀ g, fJ num den g * SJ num den ≤ pJ num den g * 2 ^ 104 := fun g => by
    unfold fJ; rw [fdiv_eq hS]; exact Int.ediv_mul_le _ hS.ne'
  have h1 : (∑ g ∈ Finset.Ico 1 256, fJ num den g) * SJ num den ≤ (∑ g ∈ Finset.Ico 1 256, pJ num den g) * 2 ^ 104 := by
    rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_le_sum fun g _ => key g
  have h2 : ∑ g ∈ Finset.Ico 1 256, pJ num den g ≤ SJ num den := by
    unfold SJ
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun g hg => by simp at hg ⊢; omega)
      (fun g _ _ => h.pJ_nonneg g)
  by_contra hc
  push Not at hc
  have : 2 ^ 104 * SJ num den < (∑ g ∈ Finset.Ico 1 256, fJ num den g) * SJ num den :=
    Int.mul_lt_mul_of_pos_right hc hS
  nlinarith [h.pJ_nonneg 0]

theorem J0.weightsOK (h : J0 num den) : WeightsOK (weights num den) := by
  rw [h.weights_eq]
  refine ⟨by simp, fun i hi => ?_, ?_⟩
  · rcases i with _ | i
    · simp only [List.getD_cons_zero]; linarith [h.fJ_sum_le]
    · simp only [List.getD_cons_succ]
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range']
      exact h.fJ_nonneg _
  · rw [List.sum_cons]
    have : ((List.range' 1 255).map (fJ num den)).sum = ∑ g ∈ Finset.Ico 1 256, fJ num den g := by
      rw [← List.sum_toFinset _ (List.nodup_range' (s := 1) (n := 255)), range'_toFinset]
    rw [this]; ring

theorem ladCount_nil (z : ℤ) : (ladCount [] z : ℤ) = if z = 0 then 1 else 0 := by
  rw [lad_closed [] z]
  have h0 : Int.fdiv 0 2 = 0 := by decide
  simp only [half, List.length_nil, List.range_zero, List.map_nil, List.sum_nil, ladPoly, List.foldl_nil, h0, add_zero]
  by_cases hz : z = 0
  · subst hz; simp
  · rw [if_neg hz]
    split_ifs with h0
    · have : z.toNat ≠ 0 := by omega
      rw [List.getD_eq_default _ _ (by simp; omega)]
      rfl
    · rfl

noncomputable def nJ (num den g : ℕ) : ℤ := (weights num den).getD g 0

theorem J0.valCount_eq (h : J0 num den) (y : ℤ) :
    (valCount (blk num den) y : ℤ) =
      if y = 0 then 2 * nJ num den 0 else if y.natAbs < 256 then nJ num den y.natAbs else 0 := by
  obtain ⟨-, -, hVL, -⟩ := exact_facts num den h.den_pos h.weightsOK
  rw [hVL y]
  have hm : (blk num den).m = [] := by unfold blk; simp only; exact ladder_nil h.hi
  rw [hm]
  simp only [List.length_nil, pow_zero, one_mul, ladCount_nil]
  simp only [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
  rw [Finset.sum_ite, Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero]
  by_cases hy0 : y = 0
  · subst hy0
    rw [if_pos rfl]
    have e1 : (Finset.range 256).filter (fun k : ℕ => (0 : ℤ) - k = 0) = {0} := by
      ext k; simp <;> omega
    have e2 : (Finset.range 256).filter (fun k : ℕ => (0 : ℤ) + k = 0) = {0} := by
      ext k; simp <;> omega
    rw [e1, e2]; simp [nJ]; ring
  · rw [if_neg hy0]
    by_cases hlt : y.natAbs < 256
    · rw [if_pos hlt]
      rcases lt_or_gt_of_ne hy0 with hneg | hpos
      · have e1 : (Finset.range 256).filter (fun k : ℕ => y - k = 0) = ∅ := by
          ext k; simp <;> omega
        have e2 : (Finset.range 256).filter (fun k : ℕ => y + k = 0) = {y.natAbs} := by
          ext k; simp <;> omega
        rw [e1, e2]; simp [nJ]
      · have e1 : (Finset.range 256).filter (fun k : ℕ => y - k = 0) = {y.natAbs} := by
          ext k; simp <;> omega
        have e2 : (Finset.range 256).filter (fun k : ℕ => y + k = 0) = ∅ := by
          ext k; simp <;> omega
        rw [e1, e2]; simp [nJ]
    · rw [if_neg hlt]
      have e1 : (Finset.range 256).filter (fun k : ℕ => y - k = 0) = ∅ := by
        ext k; simp <;> omega
      have e2 : (Finset.range 256).filter (fun k : ℕ => y + k = 0) = ∅ := by
        ext k; simp <;> omega
      rw [e1, e2]; simp

theorem J0.blk_m (h : J0 num den) : (blk num den).m = [] := by
  unfold blk; simp only; exact ladder_nil h.hi

theorem J0.PV_eq (h : J0 num den) (y : ℤ) :
    PV (blk num den) y =
      ((if y = 0 then 2 * nJ num den 0 else if y.natAbs < 256 then nJ num den y.natAbs else 0 : ℤ) : ℝ) / 2 ^ 105 := by
  unfold PV
  rw [h.blk_m, List.sum_nil, add_zero, ← h.valCount_eq y]
  push_cast; rfl

end Rime.Lemmas.Sampler.Analysis
