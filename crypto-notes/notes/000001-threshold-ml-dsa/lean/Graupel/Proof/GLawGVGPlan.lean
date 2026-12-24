import Graupel.Proof.GLawGVGDefs
import Graupel.Proof.GLawGVGPlanA
import Graupel.Proof.GLawGVGPlanChk
open Graupel Graupel.Rejection

namespace Mldsa.LawG.VG.VgplanP

lemma gap_facts : (∀ k < 4095, planMask k + 85377888 ≤ planMask (k + 1)) ∧ planMask 4095 + 85377888 ≤ P4 + planMask 0 := by
  have h := gap_ok
  unfold gapChk at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact ⟨h.1, h.2⟩

lemma mono_n : ∀ n k, k + n ≤ 4095 → planMask k + n * 85377888 ≤ planMask (k + n)
  | 0, k, _ => by simp
  | n + 1, k, h => by
    have ih := mono_n n k (by omega)
    have := gap_facts.1 (k + n) (by omega)
    rw [show k + (n + 1) = k + n + 1 by ring]
    nlinarith

lemma mask_gap {i i' : ℕ} (h : i < i') (h' : i' < 4096) :
    planMask i + 85377888 ≤ planMask i' ∧ planMask i' + 85377888 ≤ P4 + planMask i := by
  have a := mono_n (i' - i) i (by omega)
  rw [show i + (i' - i) = i' by omega] at a
  have b := mono_n (4095 - i') i' (by omega)
  rw [show i' + (4095 - i') = 4095 by omega] at b
  have c := mono_n i 0 (by omega)
  simp only [zero_add] at c
  have w := gap_facts.2
  rw [tt_eq] at w ⊢
  constructor <;> omega

lemma gap_of {lo hi off l lam lam' : ℕ} (hl : l < P4) (hlam : lam < 4096) (hlam' : lam' < 4096)
    (hhi : hi < P4) (h : planAccepts lo hi off l lam = true) (h' : planAccepts lo hi off l lam' = true)
    (hne : lam ≠ lam') :
    (85377888 : ℤ) ≤ |((l : ℤ) - planMask lam - off) % P4 - ((l : ℤ) - planMask lam' - off) % P4| := by
  obtain ⟨r1, r2⟩ := range_of hl hlam hhi h
  obtain ⟨r1', r2'⟩ := range_of hl hlam' hhi h'
  have hh : (hi : ℤ) < P4 := by exact_mod_cast hhi
  have hG : ((planMask lam : ℤ) + 85377888 ≤ planMask lam' ∧ (planMask lam' : ℤ) + 85377888 ≤ 349707832321 + planMask lam) ∨
      ((planMask lam' : ℤ) + 85377888 ≤ planMask lam ∧ (planMask lam : ℤ) + 85377888 ≤ 349707832321 + planMask lam') := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨g1, g2⟩ := mask_gap hlt hlam'
      rw [tt_eq] at g2
      exact Or.inl ⟨by exact_mod_cast g1, by exact_mod_cast g2⟩
    · obtain ⟨g1, g2⟩ := mask_gap hlt hlam
      rw [tt_eq] at g2
      exact Or.inr ⟨by exact_mod_cast g1, by exact_mod_cast g2⟩
  have ht : (P4 : ℤ) = 349707832321 := by exact_mod_cast tt_eq
  have e1 := Int.emod_def ((l : ℤ) - planMask lam - off) P4
  have e2 := Int.emod_def ((l : ℤ) - planMask lam' - off) P4
  generalize ((l : ℤ) - planMask lam - off) % P4 = a at r1 r2 e1 ⊢
  generalize ((l : ℤ) - planMask lam' - off) % P4 = a' at r1' r2' e2 ⊢
  generalize ((l : ℤ) - planMask lam - off) / P4 = K at e1
  generalize ((l : ℤ) - planMask lam' - off) / P4 = K' at e2
  rw [ht] at e1 e2 hh
  generalize (planMask lam : ℤ) = m at e1 e2 hG ⊢
  generalize (planMask lam' : ℤ) = m' at e1 e2 hG ⊢
  have hlo : (0 : ℤ) ≤ lo := Int.natCast_nonneg _
  rw [le_abs]
  rcases hG with ⟨g1', g2'⟩ | ⟨g1', g2'⟩ <;> omega

theorem plan_ok {lo hi off Y8 : ℕ} (hhi : hi < P4) (hY : Y8 + 85377888 ≤ lo) (j0 : ℕ) (hj0 : j0 < 32)
    (hw : planWindow lo hi off j0 = true) : (makePlan lo hi off Y8).OK where
  t_pos := by simp only [makePlan]; rw [tt_eq]; norm_num
  range l hl lam h := by
    simp only [makePlan, TestPlan.arg] at hl h ⊢
    exact range_of hl lam.isLt hhi h
  gap l hl lam lam' h h' hne := by
    simp only [makePlan, TestPlan.arg] at hl h h' ⊢
    exact gap_of hl lam.isLt lam'.isLt hhi h h' (fun e => hne (Fin.ext e))
  lo_pos := by simpa [makePlan] using hY
  hi_lt := by simpa [makePlan] using hhi
  ne l hl := by
    simp only [makePlan] at hl ⊢
    have hg := (group_edge hl).1
    refine ⟨⟨(rangeGroup l + 32 - j0) % 32 * 128, by omega⟩, ?_⟩
    simp only [planAccepts]
    have e : (rangeGroup l + 32 - (rangeGroup l + 32 - j0) % 32 * 128 / 128) % 32 = j0 := by omega
    rw [e]; exact hw
  sg_pos := by simp [makePlan]

lemma w3 : planWindow 36052479040 282000000000 7661000000 15 = true := by decide +kernel

theorem ok_C3 : signingPlan.OK := plan_ok (by rw [tt_eq]; norm_num) (by norm_num) 15 (by norm_num) w3

end Mldsa.LawG.VG.VgplanP
