import Refine.Aggregate.Proof.Abs
import Refine.Aggregate.Proof.Check.MathList
open Aggregate.Iop.KeyLists

open Finset Aggregate.Iop Aggregate.Iop.Entries Aggregate.Iop.KeyLists Aggregate.Iop.CompileOuter Aeneas Aeneas.Std

namespace Refine.Aggregate.Math.Check

theorem last_lt_iff {l : List ℕ} (hl : l.Pairwise (· < ·)) {x : ℕ} (hx : l.getLast? = some x)
    (n : ℕ) : x < n ↔ ∀ i ∈ l, i < n := by
  obtain ⟨t, rfl⟩ := List.getLast?_eq_some_iff.1 hx
  refine ⟨fun h i hi => ?_, fun h => h x (by simp)⟩
  rcases List.mem_append.1 hi with a | a
  · exact ((List.pairwise_append.1 hl).2.2 i a x (by simp)).trans h
  · simp at a; omega

structure Shared {α : Type} (Rel : α → ℕ → Prop) (picks : List α) (of : List ℕ) (m : ℕ) : Prop where
  len : of.length = m
  le : picks.length ≤ m
  points : ∀ c < m, ∃ x, picks[of.getD c 0]? = some x ∧ Rel x c
  kept : ∀ x ∈ picks, ∃ c < m, Rel x c

theorem Shared.nil {α : Type} (Rel : α → ℕ → Prop) : Shared Rel [] [] 0 :=
  ⟨rfl, le_rfl, by simp, by simp⟩

theorem getD_snoc {of : List ℕ} {m : ℕ} (h : of.length = m) (v c : ℕ) (hc : c < m + 1) :
    (of ++ [v]).getD c 0 = if c < m then of.getD c 0 else v := by
  split_ifs with a
  · exact List.getD_append _ _ _ _ (by omega)
  · rw [List.getD_append_right _ _ _ _ (by omega), show c - of.length = 0 by omega]; rfl

theorem Shared.again {α : Type} {Rel : α → ℕ → Prop} {picks : List α} {of : List ℕ} {m j : ℕ}
    (h : Shared Rel picks of m) (hj : j < m) (same : ∀ x, Rel x j → Rel x m) :
    Shared Rel picks (of ++ [of.getD j 0]) (m + 1) := by
  refine ⟨by simp [h.len], h.le.trans (by omega), fun c hc => ?_, fun x hx => ?_⟩
  · rw [getD_snoc h.len _ _ hc]
    split_ifs with a
    · exact h.points c a
    · obtain ⟨x, h1, h2⟩ := h.points j hj
      exact ⟨x, h1, (show m = c by omega) ▸ same x h2⟩
  · obtain ⟨c, hc, r⟩ := h.kept x hx
    exact ⟨c, by omega, r⟩

theorem Shared.new {α : Type} {Rel : α → ℕ → Prop} {picks : List α} {of : List ℕ} {m : ℕ}
    (h : Shared Rel picks of m) {y : α} (hy : Rel y m) :
    Shared Rel (picks ++ [y]) (of ++ [picks.length]) (m + 1) := by
  refine ⟨by simp [h.len], by simpa using h.le, fun c hc => ?_, fun x hx => ?_⟩
  · rw [getD_snoc h.len _ _ hc]
    split_ifs with a
    · obtain ⟨x, h1, h2⟩ := h.points c a
      refine ⟨x, ?_, h2⟩
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1, h1]
    · exact ⟨y, by simp, (show m = c by omega) ▸ hy⟩
  · rcases List.mem_append.1 hx with a | a
    · obtain ⟨c, hc, r⟩ := h.kept x a
      exact ⟨c, by omega, r⟩
    · exact ⟨m, by omega, (List.mem_singleton.1 a) ▸ hy⟩

theorem wd_val (x : U64) : KeyLists.wd x.val = wd x :=
  Fin.ext (Nat.mod_eq_of_lt (wd x).isLt)

theorem wds_eq (l : List U64) : wds l = (l.map UScalar.val).map KeyLists.wd := by
  rw [List.map_map]; exact List.map_congr_left fun x _ => (wd_val x).symm

theorem below_vals (l : List U64) : Below 64 (l.map UScalar.val) := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  exact (wd y).isLt

theorem sum_testBit (w x : ℕ) : (∑ z ∈ range w, if x.testBit z then 2 ^ z else 0) = x % 2 ^ w := by
  induction w with
  | zero => simp [Nat.mod_one]
  | succ w ih =>
    rw [sum_range_succ, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ w) with h | h <;> simp [h]

theorem bitWords_bitSet {ws : List ℕ} (h : Below 64 ws) :
    bitWords (bitSet 64 ws) ws.length = ws.map KeyLists.wd := by
  apply List.ext_getElem (by simp [bitWords])
  intro i h1 h2
  have hi : i < ws.length := by simpa using h2
  simp only [bitWords, List.getElem_map, List.getElem_range]
  refine congrArg KeyLists.wd ?_
  have e : ws[i] = ws.getD i 0 % 2 ^ 64 := by
    rw [Nat.mod_eq_of_lt (h.getD i), List.getD_eq_getElem ws 0 hi]
  refine Eq.trans ?_ ((sum_testBit 64 (ws.getD i 0)).trans e.symm)
  exact sum_congr rfl fun z hz => if_congr (mem_bitSet_add ws i (mem_range.1 hz)) rfl rfl

theorem bitWords_wds {l : List U64} {S : Finset ℕ} {m : ℕ} (hl : l.length = m)
    (h : bitSet 64 (l.map UScalar.val) = S) : bitWords S m = wds l := by
  rw [wds_eq, ← bitWords_bitSet (below_vals l), h, List.length_map, hl]

end Refine.Aggregate.Math.Check
