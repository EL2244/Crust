import ExactSeeds.Proof.Sorting
/-! # The steps on one lane, as functions on lists of bits -/
namespace Refine.Yedoma.Proof.Sorting
open _root_.ExactSeeds.Sorter (Bit)

def lowerP (l : List Bit) (step : ℕ) : List Bit :=
  (List.range (l.length - step)).foldl (init := l) fun l k => if k &&& step = 0 then l.set k (l.getD k 0 + l.getD (k + step) 0) else l
def hotP (e : List Bit) : List Bit := (List.range (Nat.clog 2 e.length)).foldl (fun l i => lowerP l (2 ^ i)) e
def moreP (l : List Bit) : List Bit := (List.range' 1 (l.length - 2)).foldl (init := l.tail) fun out i =>
  out.set (l.length - 2 - i) (out.getD (l.length - 2 - i) 0 + out.getD (l.length - 1 - i) 0)
def bothP (a b : List Bit) : List Bit := (List.range (a.length + b.length - 1)).map fun s =>
  (((List.range a.length).filter fun i => i ≤ s ∧ s - i < b.length).map fun i => a.getD i 0 * b.getD (s - i) 0).sum
def innerP (a b : List Bit) : Bit := ((a.zip b).map fun y => y.1 * y.2).sum
def fillP (ν : Bit) (l : List Bit) : List Bit := l.set 0 (l.set 0 ν).sum
def gapsP (a b : List Bit) : List Bit := (List.range a.length).map fun r => a.getD r 0 + b.getD r 0
def groupP (f ρ first : List Bit) (low high : Bit) : List Bit × List Bit :=
  (List.range' 1 3).foldl (init := ([0], [])) fun x r =>
    (x.1 ++ [high * (ρ.getD r 0 + innerP first (ρ.drop r)) + ρ.getD r 0], x.2 ++ [low * f.getD (r - 1) 0 + high * f.getD (r + 3) 0])
def inGroupP (rank g : List Bit) (ν : Bit) : List Bit :=
  let last := ((List.range 3).foldl (init := (([1], [], []) : List Bit × List Bit × List Bit)) fun x t =>
    let e := bothP x.1 [1, g.getD t 0]
    let now := moreP (hotP e)
    (e, now, x.2.2 ++ [innerP rank (gapsP now x.2.1)])).2.2
  last ++ [ν + last.sum]
def halvesP (last : List Bit) (high : Bit) : List Bit :=
  let upper := fillP high (0 :: (List.range' 1 3).map fun t => high * last.getD t 0)
  gapsP last upper ++ upper
def firstP (f : List Bit) : List Bit := hotP (bothP (bothP [1, f.getD 0 0] [1, f.getD 1 0]) (bothP [1, f.getD 2 0] [1, f.getD 3 0]))
def withinP (f ρ : List Bit) (ν : Bit) : List Bit :=
  let low := innerP ρ (moreP (firstP f))
  let x := groupP f ρ (firstP f) low (ν + low)
  halvesP (inGroupP (fillP ν x.1) x.2 ν) (ν + low)
/-- The list of len bits with a one at place N. -/
def unitP (len N : ℕ) : List Bit := (List.range len).map fun k => if N = k then 1 else 0

theorem first_unit : ∀ a b c d : Bit,
    hotP (bothP (bothP [1, a] [1, b]) (bothP [1, c] [1, d])) = unitP 5 (a.val + b.val + c.val + d.val) := by decide +kernel
/-- The ranks inside the group, which read no flag. -/
def rankP (ρ first : List Bit) (high : Bit) : List Bit := (groupP [] ρ first 0 high).1
theorem group_eq (f ρ first : List Bit) (low high : Bit) : groupP f ρ first low high = (rankP ρ first high,
    [low * f.getD 0 0 + high * f.getD 4 0, low * f.getD 1 0 + high * f.getD 5 0, low * f.getD 2 0 + high * f.getD 6 0]) := rfl
theorem rank_unit : ∀ len ∈ [7, 8], ∀ N < 5, ∀ ρ < len, innerP (unitP len ρ) (moreP (unitP 5 N)) = (if ρ < N then 1 else 0) ∧
    (ρ < N → fillP 1 (rankP (unitP len ρ) (unitP 5 N) 0) = unitP 4 ρ) ∧
    (N ≤ ρ → ρ - N < 4 → fillP 1 (rankP (unitP len ρ) (unitP 5 N) 1) = unitP 4 (ρ - N)) := by decide +kernel
theorem inGroup_unit : ∀ a b c : Bit, ∀ t < 4, [a, b, c, 1].getD t 0 = 1 →
    inGroupP (unitP 4 (([a, b, c].take t).map (·.val)).sum) [a, b, c] 1 = unitP 4 t := by decide +kernel
theorem halves_unit : ∀ t < 4, halvesP (unitP 4 t) 0 = unitP 8 t ∧ halvesP (unitP 4 t) 1 = unitP 8 (t + 4) := by decide +kernel
theorem rank_zero : ∀ len ∈ [7, 8], ∀ N < 5, innerP (List.replicate len 0) (moreP (unitP 5 N)) = 0 ∧
    halvesP (inGroupP (fillP 0 (rankP (List.replicate len 0) (unitP 5 N) 0)) [0, 0, 0] 0) 0 = List.replicate 8 0 := by decide +kernel

theorem val_le (a : Bit) : a.val ≤ 1 := by revert a; decide
theorem within_zero {len : ℕ} (hl : len = 7 ∨ len = 8) (f : List Bit) : withinP f (List.replicate len 0) 0 = List.replicate 8 0 := by
  have h := rank_zero len (by simpa using hl) ((f.getD 0 0).val + (f.getD 1 0).val + (f.getD 2 0).val + (f.getD 3 0).val) (by
    have := val_le (f.getD 0 0); have := val_le (f.getD 1 0); have := val_le (f.getD 2 0); have := val_le (f.getD 3 0); omega)
  simp only [withinP, firstP, first_unit, h.1, group_eq, add_zero, zero_mul, h.2]
theorem within_unit {len t : ℕ} (hl : len = 7 ∨ len = 8) (a b c d e f g h : Bit) (ht : t < 8)
    (h1 : [a, b, c, d, e, f, g, h].getD t 0 = 1) (h2 : (([a, b, c, d, e, f, g, h].take t).map (·.val)).sum < len) :
    withinP [a, b, c, d, e, f, g, h] (unitP len (([a, b, c, d, e, f, g, h].take t).map (·.val)).sum) 1 = unitP 8 t := by
  have := val_le a; have := val_le b; have := val_le c; have := val_le d; have := val_le e; have := val_le f; have := val_le g
  obtain ⟨r1, r2, r3⟩ := rank_unit len (by simpa using hl) (a.val + b.val + c.val + d.val) (by omega) _ h2
  have one : (1 : Bit).val = 1 := rfl
  have two : (1 : Bit) + 1 = 0 := rfl
  by_cases h4 : t < 4
  · have lt : (([a, b, c, d, e, f, g, h].take t).map (·.val)).sum < a.val + b.val + c.val + d.val := by
      interval_cases t <;> simp at h1 <;> simp [h1, one] <;> omega
    have i := inGroup_unit a b c t h4 (by interval_cases t <;> simp at h1 ⊢ <;> exact h1)
    have e : (([a, b, c].take t).map (·.val)).sum = (([a, b, c, d, e, f, g, h].take t).map (·.val)).sum := by
      interval_cases t <;> rfl
    rw [e] at i
    simp only [withinP, firstP, List.getD_cons_zero, List.getD_cons_succ, first_unit, r1, if_pos lt, two, group_eq, r2 lt, one_mul,
      zero_mul, add_zero, i, (halves_unit t h4).1]
  · obtain ⟨t, rfl⟩ : ∃ s, t = s + 4 := ⟨t - 4, by omega⟩
    have h4 : t < 4 := by omega
    have e' : (([a, b, c, d, e, f, g, h].take (t + 4)).map (·.val)).sum = a.val + b.val + c.val + d.val +
        (([e, f, g].take t).map (·.val)).sum := by interval_cases t <;> simp <;> omega
    have le : (([e, f, g].take t).map (·.val)).sum < 4 := by interval_cases t <;> simp <;> omega
    have i := inGroup_unit e f g t h4 (by interval_cases t <;> simp at h1 ⊢ <;> exact h1)
    rw [e'] at r1 r3 ⊢
    have r := r3 (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at r
    simp only [withinP, firstP, List.getD_cons_zero, List.getD_cons_succ, first_unit, r1, if_neg (Nat.not_lt.2 (Nat.le_add_right _ _)),
      group_eq, r, one_mul, zero_mul, add_zero, zero_add, i, (halves_unit t h4).2]

/-- The symmetric forms from the digits of a count. -/
def formsP (d : List Bit) : List Bit :=
  (List.range' 1 8).foldl (init := [1]) fun e r => e ++ [d.getD r.log2 0 * e.getD (r - 2 ^ r.log2) 0]
theorem forms_unit : ∀ a b c d : Bit, Nat.ofDigits 2 [a.val, b.val, c.val, d.val] ≤ 8 →
    hotP (formsP [a, b, c, d]) = unitP 9 (Nat.ofDigits 2 [a.val, b.val, c.val, d.val]) := by decide +kernel

/-! ## Lists read as rows -/
open _root_.ExactSeeds.Sorter (above fill ones) in
theorem more_get (l : List Bit) {k : ℕ} (hk : k < l.length - 1) : (moreP l).getD k 0 = above (l.length - 1) (l.getD · 0) k := by
  have h : ∀ i ≤ l.length - 2, let out := (List.range' 1 i).foldl (fun out i =>
      out.set (l.length - 2 - i) (out.getD (l.length - 2 - i) 0 + out.getD (l.length - 1 - i) 0)) l.tail;
      out.length = l.length - 1 ∧ ∀ k < l.length - 1,
        out.getD k 0 = if l.length - 2 - i ≤ k then above (l.length - 1) (l.getD · 0) k else l.getD (k + 1) 0 := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨by simp, fun k hk => ?_⟩
      have e : l.tail.getD k 0 = l.getD (k + 1) 0 := by cases l <;> simp
      rw [List.range'_zero, List.foldl_nil, e]
      split_ifs with c
      · rw [above, show l.length - 1 = k + 1 by omega, Finset.sum_Ioc_succ_top le_rfl]; simp
      · rfl
    | succ i ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by rw [List.length_set, h1], fun k hk => ?_⟩
      by_cases c : k = l.length - 2 - (1 + 1 * i)
      · subst c
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some, h2 _ hk, h2 _ (by omega), if_neg (by omega),
          if_pos (by omega), if_pos (by omega), above, above, show l.length - 1 - (1 + 1 * i) = l.length - 2 - (1 + 1 * i) + 1 by omega,
          ← Finset.insert_Ioc_add_one_left_eq_Ioc (by omega : l.length - 2 - (1 + 1 * i) < l.length - 1), Finset.sum_insert (by simp)]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c), ← List.getD_eq_getElem?_getD, h2 k hk]
        split_ifs <;> first | rfl | omega
  exact ((h _ le_rfl).2 k hk).trans (if_pos (by omega))
theorem sum_get (l : List Bit) : l.sum = ∑ i ∈ Finset.range l.length, l.getD i 0 := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, ih, add_comm]; simp
open _root_.ExactSeeds.Sorter (fill) in
theorem fill_get (ν : Bit) {l : List Bit} (hl : 1 ≤ l.length) (r : ℕ) : (fillP ν l).getD r 0 = fill ν l.length (l.getD · 0) r := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_length_pos hl
  cases r with
  | zero => simp [fillP, fill, sum_get, Finset.sum_Ico_eq_sum_range, add_comm 1]
  | succ r =>
    simp only [fillP, fill, List.set_cons_zero, List.getD_cons_succ, List.length_cons, Nat.succ_ne_zero, if_false]
    split_ifs with c
    · rfl
    · exact List.getD_eq_default _ _ (by omega)
open _root_.ExactSeeds.Sorter (ones) in
theorem ones_get (l : List Bit) (t : ℕ) : ones (l.getD · 0) t = ((l.take t).map (·.val)).sum := by
  have hv : ∀ x : Bit, (if x = 1 then 1 else 0) = x.val := by decide
  induction t with
  | zero => simp [ones]
  | succ t ih =>
    rw [ExactSeeds.Proof.Sorter.ones_succ, ih, hv, List.take_add_one]
    by_cases c : t < l.length <;> simp [c]
theorem unit_get (len N k : ℕ) : (unitP len N).getD k 0 = if N = k ∧ k < len then 1 else 0 := by
  by_cases c : k < len <;> simp [unitP, c]
end Refine.Yedoma.Proof.Sorting
