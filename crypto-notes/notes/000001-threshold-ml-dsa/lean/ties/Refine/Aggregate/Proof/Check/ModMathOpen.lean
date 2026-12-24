import Refine.Aggregate.Proof.Check.MathOpen
open Aggregate.Iop.KeyLists Refine.Aggregate

open Finset Aggregate.Iop Aeneas Aeneas.Std

namespace Aggregate.Reader.Mod
open Aggregate.Iop.Mod.Scheme Refine.Aggregate.Math.Check
open Aggregate.Iop.CompileOuter hiding kindOf pinOf game Lost Unsound wordBuild
open Aggregate.Iop.Entries (Bytes Entry Call listed gives)
open Aggregate.Iop.KeyLists (Addr Salt Dig7 Lst addr tr wd saltOf bitWords Short207 Solver)
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)
open Aggregate.Iop.Mod.Indices (classOf)

def _root_.Refine.Aggregate.classForm (n : ℕ) : Option (ℕ × ℕ) :=
  if n = 0 then none else if n ≤ 256 then some (8, 8) else if n ≤ 1024 then some (10, 10)
  else if n ≤ 16128 then some (14, 12) else none

theorem _root_.Refine.Aggregate.classForm_eq (n : ℕ) : classForm n =
    if 1 ≤ n ∧ n ≤ 16128 then some ((classOf n).lc, (classOf n).ln) else none := by
  unfold classForm classOf
  split_ifs <;> first | rfl | omega

theorem _root_.Refine.Aggregate.class_cases (n : ℕ) :
    (n ≤ 256 ∧ classOf n = ⟨8, 8⟩ ∧ (classOf n).H = 256) ∨
    (256 < n ∧ n ≤ 1024 ∧ classOf n = ⟨10, 10⟩ ∧ (classOf n).H = 1024) ∨
    (1024 < n ∧ classOf n = ⟨14, 12⟩ ∧ (classOf n).H = 4032) := by
  unfold classOf
  split_ifs with a b
  · exact Or.inl ⟨a, rfl, by decide⟩
  · exact Or.inr (Or.inl ⟨by omega, b, rfl, by decide⟩)
  · exact Or.inr (Or.inr ⟨by omega, rfl, by decide⟩)

open Classical in
theorem _root_.Refine.Aggregate.opens_iff (com : Words Nw) : Opens com ↔
    (vals com).getD 0 0 % 256 = 0x7d ∧ (vals com).getD 0 0 &&& 0xfffffe00 = 0 ∧
      (1 ≤ listSize com ∧ listSize com ≤ 16128) ∧
      com.1.length = (15 + if unitOf com then 0 else listSize com) ∧ 0 ∉ weights com ∧
      ¬ (¬ unitOf com ∧ ∀ w ∈ weights com, w = 1) ∧
      (¬ unitOf com → (weights com).sum < 2 ^ 64) := by
  rw [spare_iff, getD_vals, Opens]
  simp only [and_assoc]
  refine and_congr (by norm_num) (and_congr_right' (and_congr_right' (and_congr_right fun hn =>
    and_congr_right fun hl => ?_)))
  rw [totalOf_eq (by convert hl)]
  by_cases h : unitOf com
  · have : weights com = [] := by simp [weights, hl, h]
    simp [weightOf, h, this]; omega
  · have e : (weights com).length = listSize com := by simp [weights, hl, h]
    have a : 0 ∉ weights com ↔ ∀ x ∈ weights com, x ≠ 0 :=
      ⟨fun a x hx hz => a (hz ▸ hx), fun a hz => a 0 hz rfl⟩
    rw [a, forall_mem_iff_getD, forall_mem_iff_getD, e]
    simp [weightOf, h, getD_weights, -List.getD_eq_getElem?_getD]

theorem _root_.Refine.Aggregate.weightOf_eq {com : Words Nw} (h : Opens com) {j : ℕ} (hj : j < listSize com) :
    weightOf com j = ((vals com)[15 + j]?).getD 1 := by
  have hl := h.2.2.2.2.1
  unfold weightOf
  split_ifs with u
  · rw [if_pos u] at hl
    rw [List.getElem?_eq_none (by simp [hl])]; rfl
  · rw [if_neg u] at hl
    have : 15 + j < (vals com).length := by simp [hl]; omega
    rw [← getD_vals, List.getD_eq_getElem _ _ this, List.getElem?_eq_getElem this]; rfl

theorem _root_.Refine.Aggregate.length_ge {com : Words Nw} (h : Opens com) : 15 ≤ com.1.length := by
  have := h.2.2.2.2.1; omega

theorem _root_.Refine.Aggregate.weightTo_lt {com : Words Nw} (h : Opens com) (S : Finset ℕ) {m : ℕ}
    (hm : m ≤ listSize com) : weightTo (weightOf com) S m < 2 ^ 64 :=
  lt_of_le_of_lt (weightTo_le _ _ hm) h.2.2.2.2.2.2.2

theorem _root_.Refine.Aggregate.sum_take_indices_lt {com : Words Nw} (h : Opens com) {l : List ℕ}
    (hl : l.Pairwise (· < ·)) (hn : ∀ i ∈ l, i < listSize com) (m : ℕ) :
    ((l.map (weightOf com)).take m).sum < 2 ^ 64 := by
  refine lt_of_le_of_lt (sum_take_le _ _) ?_
  rw [sum_map_rising _ hl, ← weightTo_all _ (n := listSize com) (by simpa using hn)]
  exact weightTo_lt h _ le_rfl

end Aggregate.Reader.Mod
