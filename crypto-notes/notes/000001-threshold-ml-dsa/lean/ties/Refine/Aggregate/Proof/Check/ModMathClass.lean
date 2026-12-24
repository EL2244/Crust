import Aggregate.Outer.Proof.Indices.Cover
import Refine.Aggregate.Proof.Check.ModMathOpen
open Refine.Aggregate

namespace Aggregate.Reader.Mod
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)
open Aggregate.Iop.Mod.Indices (classOf)

def _root_.Refine.Aggregate.leavesOf (lc cls : ℕ) : Option ℕ :=
  let p : ℕ × ℕ := if lc = 8 then (16, 20) else if lc = 10 then (24, 28) else (48, 52)
  if cls = p.1 ∨ cls = p.1 + 2 then some 1 else if cls = p.2 ∨ cls = p.2 + 2 then some 4 else none

theorem _root_.Refine.Aggregate.leavesOf_table : ∀ b : Fin 256, ∀ x ∈ [(8, 8), (10, 10), (14, 12)], leavesOf x.1 b =
    (table.lookup b.val).bind fun y => if (y.1, y.2.1) = x then some y.2.2 else none := by
  decide +kernel

theorem _root_.Refine.Aggregate.class_mem (n : ℕ) : ((classOf n).lc, (classOf n).ln) ∈ [(8, 8), (10, 10), (14, 12)] := by
  rcases class_cases n with h | h | h <;> simp [h]

theorem _root_.Refine.Aggregate.holds {n : ℕ} (h : n ≤ 16128) : (classOf n).Holds n := (Mod.Indices.class_all.1 n h).1

theorem _root_.Refine.Aggregate.leavesOf_cases {lc cls k : ℕ} (h : leavesOf lc cls = some k) : k = 1 ∨ k = 4 := by
  unfold leavesOf at h
  dsimp only at h
  split_ifs at h <;> simp_all

theorem _root_.Refine.Aggregate.serves_of_leaves {n k : ℕ} {b : Cls} (h1 : 1 ≤ n) (h2 : n ≤ 16128)
    (h : leavesOf (classOf n).lc b.val = some k) :
    Serves b n ∧ innerCount b = k ∧ shape b = classOf n := by
  rw [leavesOf_table b _ (class_mem n)] at h
  obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h with e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have hs : shape b = classOf n := by
    simp [shape, hy, e1, e2]
  refine ⟨⟨by simp [hy], hs, h1, h2⟩, ?_, hs⟩
  simpa [innerCount, hy] using h

theorem _root_.Refine.Aggregate.not_serves {n : ℕ} {b : Cls} (h : leavesOf (classOf n).lc b.val = none) : ¬ Serves b n := by
  rintro ⟨a, hs, -⟩
  rw [leavesOf_table b _ (class_mem n)] at h
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 a
  simp only [shape, hy, Option.map_some, Option.getD_some] at hs
  simp [hy, ← hs] at h

theorem _root_.Refine.Aggregate.entryLen_le {n : ℕ} : entryLen n ≤ 511 := by
  unfold entryLen
  rcases class_cases n with h | h | h <;> omega

theorem _root_.Refine.Aggregate.entryLen_pos (n : ℕ) : 1 ≤ entryLen n := Nat.le_add_right _ _

def _root_.Refine.Aggregate.pinRows : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 8, 0x001000000108087d, 7379), (18, 8, 8, 0x001200000108087d, 8331),
    (20, 8, 8, 0x001400000108087d, 9118), (22, 8, 8, 0x001600000108087d, 9860),
    (24, 10, 10, 0x00180000010a0a7d, 7505), (26, 10, 10, 0x001a0000010a0a7d, 8511),
    (28, 10, 10, 0x001c0000010a0a7d, 9368), (30, 10, 10, 0x001e0000010a0a7d, 10152),
    (48, 14, 12, 0x00300000010c0e7d, 7771), (50, 14, 12, 0x00320000010c0e7d, 8369),
    (52, 14, 12, 0x00340000010c0e7d, 9492), (54, 14, 12, 0x00360000010c0e7d, 10340)]

theorem _root_.Refine.Aggregate.rows_named : ∀ b : Fin 256, ∀ x ∈ [(8, 8), (10, 10), (14, 12)],
    (leavesOf x.1 b ≠ none ↔ ∃ r ∈ pinRows, (r.2.1, r.2.2.1) = x ∧ r.1 = b.val) := by
  decide +kernel

def _root_.Refine.Aggregate.czOf (s : Shape) : ℕ := if s.ln = 12 then 21 else 19

def _root_.Refine.Aggregate.headOf (n cls : ℕ) : ℕ := 1 + (leavesOf (classOf n).lc cls).getD 4 * entryLen n

def _root_.Refine.Aggregate.rowBytes (n : ℕ) (r : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  (r.2.2.2.2 + 4 * (czOf (classOf n) + 24)) * 8 + headOf n r.1

def _root_.Refine.Aggregate.mostTo (n m : ℕ) : ℕ := (pinRows.take m).foldl (fun most r =>
  if (r.2.1, r.2.2.1) = ((classOf n).lc, (classOf n).ln) then max (rowBytes n r) most else most) 0

theorem _root_.Refine.Aggregate.mostTo_succ (n : ℕ) {m : ℕ} (hm : m < pinRows.length) : mostTo n (m + 1) =
    if (pinRows[m].2.1, pinRows[m].2.2.1) = ((classOf n).lc, (classOf n).ln) then
      max (rowBytes n pinRows[m]) (mostTo n m) else mostTo n m := by
  rw [mostTo, List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hm]; rfl

theorem _root_.Refine.Aggregate.rowBytes_lt (n : ℕ) : ∀ r ∈ pinRows, rowBytes n r < 2 ^ 17 := by
  intro r hr
  have a : ∀ r ∈ pinRows, r.2.2.2.2 ≤ 10340 := by decide +kernel
  have := a r hr
  have e := entryLen_le (n := n)
  have c : czOf (classOf n) ≤ 21 := by unfold czOf; split_ifs <;> omega
  have k : (leavesOf (classOf n).lc r.1).getD 4 ≤ 4 := by
    cases h : leavesOf (classOf n).lc r.1 with
    | none => simp
    | some k => rcases leavesOf_cases h with rfl | rfl <;> simp
  have := Nat.mul_le_mul k e
  unfold rowBytes headOf
  omega

theorem _root_.Refine.Aggregate.filter_class (lc ln : ℕ) :
    table.filter (fun x => (⟨x.2.1, x.2.2.1⟩ : Shape) = ⟨lc, ln⟩) =
      table.filter fun x => x.2.1 == lc && x.2.2.1 == ln :=
  List.filter_congr fun x _ => by rw [Bool.eq_iff_iff]; simp

theorem _root_.Refine.Aggregate.max_four (e a b c d z w : ℕ) (ha : a ≤ d) (hb : b ≤ d) (hc : c ≤ d) (hw : 4 * (z + 24) + d = w) :
    (([(1, a, z), (1, b, z), (4, c, z), (4, d, z)] : List (ℕ × ℕ × ℕ)).map fun y =>
      1 + y.1 * e + 8 * (4 * (y.2.2 + 24) + y.2.1)).foldr max 0 = 1 + 4 * e + 8 * w := by
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  omega

theorem _root_.Refine.Aggregate.maxLen_eq (n : ℕ) : maxLen n = 1 + 4 * entryLen n +
    8 * (if n ≤ 256 then 10032 else if n ≤ 1024 then 10324 else 10520) := by
  have m : ∀ (lc ln : ℕ) (l : List (ℕ × ℕ × ℕ)), classOf n = ⟨lc, ln⟩ →
      (table.filter fun x => x.2.1 == lc && x.2.2.1 == ln).map
        (fun x => (x.2.2.2, (maxWords.lookup x.1).getD 0, cz (.ofNat _ x.1))) = l →
      maxLen n = (l.map fun y => 1 + y.1 * entryLen n + 8 * (4 * (y.2.2 + 24) + y.2.1)).foldr max 0 := by
    intro lc ln l h hl
    rw [← hl, maxLen, h, filter_class, List.map_map]
    rfl
  rcases class_cases n with h | h | h
  · rw [m 8 8 [(1, 7379, 19), (1, 8331, 19), (4, 9118, 19), (4, 9860, 19)] h.2.1 (by decide +kernel),
      if_pos h.1]
    exact max_four _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  · rw [m 10 10 [(1, 7505, 19), (1, 8511, 19), (4, 9368, 19), (4, 10152, 19)] h.2.2.1 (by decide +kernel),
      if_neg (by omega), if_pos h.2.1]
    exact max_four _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  · rw [m 14 12 [(1, 7771, 21), (1, 8369, 21), (4, 9492, 21), (4, 10340, 21)] h.2.1 (by decide +kernel),
      if_neg (by omega), if_neg (by omega)]
    exact max_four _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem _root_.Refine.Aggregate.mostTo_all (n : ℕ) : mostTo n 12 = maxLen n := by
  rw [maxLen_eq]
  rcases class_cases n with h | h | h
  · simp [mostTo, pinRows, rowBytes, headOf, leavesOf, h.2.1, h.1, czOf]; omega
  · simp [mostTo, pinRows, rowBytes, headOf, leavesOf, h.2.2.1, h.2.1, not_le.2 h.1, czOf]; omega
  · simp [mostTo, pinRows, rowBytes, headOf, leavesOf, h.2.1, show ¬ n ≤ 256 by omega, not_le.2 h.1, czOf]
    omega

theorem _root_.Refine.Aggregate.maxLen_pos (n : ℕ) : 0 < maxLen n := by rw [maxLen_eq]; omega

end Aggregate.Reader.Mod
