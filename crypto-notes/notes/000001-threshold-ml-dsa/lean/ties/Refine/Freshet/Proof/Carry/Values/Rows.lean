import Refine.Freshet.Statement.Prepare.Relay
import Refine.Freshet.Proof.Bridge.Sharing
/-! # The places of the values in both rows of a holding -/
noncomputable section
namespace Refine.Freshet.Whole.Rows
open Common Rust Spec Prepare Classical Function Polynomial Finset
open Refine.RangeKeys (list_ext! range_map_get cut_get append_get! take_get! drop_get! cut_length get_inj)
open Refine.RangeKeys.Bridge (blend_get blend_length points_get ofFn_get flatten_get flatten_length)
open Refine.RangeKeys.Spec (Vals cut lagrange points blend)
open _root_.Freshet
open Refine.Freshet.Prepare.Sharing
variable [Lock] {Y : Setting} {g : Group}

section Flat
omit [Lock]
variable {n k : ℕ}
theorem flat_length (v : Fin n → Fin k → Fq) : (flat v).length = k * n := flatten_length _ fun _ => List.length_ofFn
theorem flat_get (v : Fin n → Fin k → Fq) (a : Fin n) (j : Fin k) : (flat v)[k * a.val + j.val]! = v a j :=
  (flatten_get _ (fun _ => List.length_ofFn) a j.isLt).trans (ofFn_get ..)
theorem split_index {i : ℕ} (h : i < k * n) : ∃ (a : Fin n) (j : Fin k), i = k * a.val + j.val :=
  have hk : 0 < k := Nat.pos_of_ne_zero fun c => by simp [c] at h
  ⟨⟨i / k, Nat.div_lt_of_lt_mul h⟩, ⟨i % k, Nat.mod_lt _ hk⟩, (Nat.div_add_mod ..).symm⟩
theorem index_lt (a : Fin n) (j : Fin k) : k * a.val + j.val < k * n := by
  have := Nat.mul_le_mul_left k (Nat.succ_le_of_lt a.isLt); have := j.isLt
  rw [Nat.mul_succ] at *; omega
end Flat

theorem coords_ofVals (ok : Y.Ok) (v : Vals) (p : ℕ) (c : Fin 9) : Y.coords (ofVals v p) c = v[p + c.val]! := by
  obtain ⟨y, hy⟩ := ok.onto fun c => v[p + c.val]!
  have e : ofVals v p = y := by
    rw [← ok.coords y, hy]
    exact sum_congr rfl fun j hj => by rw [Nat.zero_add, ofFn_get _ ⟨j, mem_range.1 hj⟩]
  rw [e, hy]
theorem rowVals_length (r : Fin Y.G.V → Fin 4 → F) : (rowVals r).length = 36 * Y.G.V := flatten_length _ fun _ => flat_length _
theorem rowVals_get (r : Fin Y.G.V → Fin 4 → F) (v : Fin Y.G.V) (k : Fin 4) (c : Fin 9) :
    (rowVals r)[36 * v.val + 9 * k.val + c.val]! = Y.coords (r v k) c := by
  rw [add_assoc, rowVals, flatten_get (m := 36) _ (fun _ => flat_length _) v (index_lt k c), flat_get]
theorem ofVals_rowVals (ok : Y.Ok) (r : Fin Y.G.V → Fin 4 → F) (v k) : ofVals (rowVals r) (36 * v.val + 9 * k.val) = r v k := by
  rw [← ok.coords (r v k)]
  exact sum_congr rfl fun j hj => by rw [rowVals_get r v k ⟨j, mem_range.1 hj⟩, Nat.zero_add, ofFn_get _ ⟨j, mem_range.1 hj⟩]
theorem split_rows {i : ℕ} (h : i < 36 * Y.G.V) : ∃ (v : Fin Y.G.V) (k : Fin 4) (c : Fin 9), i = 36 * v.val + 9 * k.val + c.val :=
  ⟨⟨i / 36, by omega⟩, ⟨i % 36 / 9, by omega⟩, ⟨i % 9, by omega⟩, by dsimp only; omega⟩
/-- Rows of 36 values a view are the rows of the elements that they give. -/
theorem rowVals_ofVals (ok : Y.Ok) (x : Vals) (a : ℕ) (h : a + 36 * Y.G.V ≤ x.length) :
    rowVals (Y := Y) (fun v k => ofVals x (a + 36 * v.val + 9 * k.val)) = cut x a (36 * Y.G.V) := by
  refine list_ext! (by rw [rowVals_length, cut_length]; omega) fun i hi => ?_
  rw [rowVals_length] at hi
  rw [cut_get _ _ _ _ hi]
  obtain ⟨v, k, c, rfl⟩ := split_rows hi
  rw [rowVals_get, coords_ofVals ok]; simp only [add_assoc]

theorem keyLots_le : Y.shape.keyLots ≤ Y.lots := by unfold Setting.lots Shape.lots; omega
theorem width_eq : Y.G.views.Gp * 256 = Y.s.width := Nat.mul_comm ..
theorem lots_eq (hg : g.s = Y.s) : Y.shape.lots g = Y.lots := by unfold Setting.lots Shape.lots Shape.kept; rw [hg]; rfl
theorem low_eq (hg : g.s = Y.s) : Y.shape.low g = 17 * Y.lots + 17 * Y.shape.keyLots + 17 + 36 * Y.G.V + 16 := by
  rw [Shape.low, Shape.locksAt, Shape.masterAt, Shape.openingsAt, lots_eq hg]; rfl
theorem high_eq (hg : g.s = Y.s) : Y.shape.high g = Y.s.width * Y.lots + 10 := by rw [Shape.high, lots_eq hg, hg]

variable (h : Dealing.Holding Y.G) (m : Masks Y)
theorem lowOf_parts : (flat h.seed).length = 17 * Y.lots ∧ ((flat h.op).take (17 * Y.shape.keyLots)).length = 17 * Y.shape.keyLots ∧
    (List.ofFn h.master).length = 17 ∧ (rowVals h.rows).length = 36 * Y.G.V ∧ (List.ofFn m.1).length = 16 := by
  have := keyLots_le (Y := Y)
  refine ⟨flat_length _, ?_, List.length_ofFn, rowVals_length _, List.length_ofFn⟩
  rw [List.length_take, flat_length]; show min _ (17 * Y.lots) = _; omega
theorem lowOf_len : (lowOf h m).length = 17 * Y.lots + 17 * Y.shape.keyLots + 17 + 36 * Y.G.V + 16 := by
  obtain ⟨a, b, c, d, e⟩ := lowOf_parts h m
  simp only [lowOf, List.length_append, a, b, c, d, e]
theorem highOf_len : (highOf h m).length = Y.s.width * Y.lots + 10 := by
  rw [highOf, List.length_append, flat_length, List.length_ofFn, width_eq]
theorem lowOf_seed (b : Lot Y) (j : Fin 17) : (lowOf h m)[17 * b.val + j.val]! = h.seed b j := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := lowOf_parts h m
  have := index_lt b j
  simp only [lowOf, List.append_assoc]
  rw [append_get!, if_pos (by omega)]; exact flat_get h.seed b j
theorem lowOf_op (b : Lot Y) (hb : b.val < Y.shape.keyLots) (j : Fin 17) : (lowOf h m)[17 * Y.lots + 17 * b.val + j.val]! = h.op b j := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := lowOf_parts h m
  have := j.isLt
  simp only [lowOf, List.append_assoc]
  rw [append_get!, if_neg (by omega), append_get!, if_pos (by omega), take_get! _ _ _ (by omega), l1, add_assoc, Nat.add_sub_cancel_left]
  exact flat_get h.op b j
theorem lowOf_master (j : Fin 17) : (lowOf h m)[17 * Y.lots + 17 * Y.shape.keyLots + j.val]! = h.master j := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := lowOf_parts h m
  have := j.isLt
  rw [lowOf, append_get!, if_pos (by simp only [List.length_append]; omega), append_get!, if_pos (by simp only [List.length_append]; omega),
    append_get!, if_neg (by simp only [List.length_append]; omega), List.length_append, l1, l2, Nat.add_sub_cancel_left, ofFn_get]
theorem lowOf_rows {i : ℕ} (hi : i < 36 * Y.G.V) : (lowOf h m)[17 * Y.lots + 17 * Y.shape.keyLots + 17 + i]! = (rowVals h.rows)[i]! := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := lowOf_parts h m
  rw [lowOf, append_get!, if_pos (by simp only [List.length_append]; omega), append_get!, if_neg (by simp only [List.length_append]; omega),
    List.length_append, List.length_append, l1, l2, l3, Nat.add_sub_cancel_left]
theorem lowOf_mask (r : Fin 16) : (lowOf h m)[17 * Y.lots + 17 * Y.shape.keyLots + 17 + 36 * Y.G.V + r.val]! = m.1 r := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := lowOf_parts h m
  rw [lowOf, append_get!, if_neg (by simp only [List.length_append]; omega), List.length_append, List.length_append, List.length_append,
    l1, l2, l3, l4, Nat.add_sub_cancel_left, ofFn_get]
theorem highOf_packed (b : Lot Y) (j : Fin (Y.G.views.Gp * 256)) : (highOf h m)[Y.s.width * b.val + j.val]! = h.packed b j := by
  rw [highOf, ← width_eq, append_get!, if_pos (by rw [flat_length]; exact index_lt b j)]; exact flat_get h.packed b j
theorem highOf_mask (r : Fin 10) : (highOf h m)[Y.s.width * Y.lots + r.val]! = m.2 r := by
  rw [highOf, ← width_eq, append_get!, flat_length, if_neg (Nat.not_lt.2 (Nat.le_add_right ..)), Nat.add_sub_cancel_left, ofFn_get]
/-- The parts of both rows as lists. -/
theorem cut_seed (b : Lot Y) : cut (lowOf h m) (17 * b.val) 17 = .ofFn (h.seed b) :=
  list_ext! (by have := b.isLt; rw [cut_length, lowOf_len, List.length_ofFn]; omega) fun j hj => by
    have hj : j < 17 := hj.trans_le (by rw [cut_length]; omega)
    rw [cut_get _ _ _ _ hj, lowOf_seed h m b ⟨j, hj⟩, ofFn_get _ ⟨j, hj⟩]
theorem cut_op (b : Lot Y) (hb : b.val < Y.shape.keyLots) : cut (lowOf h m) (17 * Y.lots + 17 * b.val) 17 = .ofFn (h.op b) :=
  list_ext! (by rw [cut_length, lowOf_len, List.length_ofFn]; omega) fun j hj => by
    have hj : j < 17 := hj.trans_le (by rw [cut_length]; omega)
    rw [cut_get _ _ _ _ hj, lowOf_op h m b hb ⟨j, hj⟩, ofFn_get _ ⟨j, hj⟩]
theorem cut_master : cut (lowOf h m) (17 * Y.lots + 17 * Y.shape.keyLots) 17 = .ofFn h.master :=
  list_ext! (by rw [cut_length, lowOf_len, List.length_ofFn]; omega) fun j hj => by
    have hj : j < 17 := hj.trans_le (by rw [cut_length]; omega)
    rw [cut_get _ _ _ _ hj, lowOf_master h m ⟨j, hj⟩, ofFn_get _ ⟨j, hj⟩]
theorem cut_rows : cut (lowOf h m) (17 * Y.lots + 17 * Y.shape.keyLots + 17) (36 * Y.G.V) = rowVals h.rows :=
  list_ext! (by rw [cut_length, lowOf_len, rowVals_length]; omega) fun j hj => by
    have hj : j < 36 * Y.G.V := hj.trans_le (by rw [cut_length]; omega)
    rw [cut_get _ _ _ _ hj, lowOf_rows h m hj]
theorem cut_packed (b : Lot Y) : cut (highOf h m) (Y.s.width * b.val) Y.s.width = .ofFn (h.packed b) := by
  have := Nat.mul_le_mul_left Y.s.width (Nat.succ_le_of_lt b.isLt)
  rw [Nat.mul_succ] at this
  refine list_ext! (by rw [cut_length, highOf_len, List.length_ofFn, width_eq]; omega) fun j hj => ?_
  have hj : j < Y.s.width := hj.trans_le (by rw [cut_length]; omega)
  rw [cut_get _ _ _ _ hj, highOf_packed h m b ⟨j, width_eq ▸ hj⟩, ofFn_get _ ⟨j, width_eq ▸ hj⟩]

theorem rows_holdingFrom (ok : Y.Ok) (hg : g.s = Y.s) {low high : Vals} (hl : low.length = Y.shape.low g) (hh : high.length = Y.shape.high g)
    (x : Bytes) : lowOf (holdingFrom Y low high x).1 (holdingFrom Y low high x).2 = low ∧
      highOf (holdingFrom Y low high x).1 (holdingFrom Y low high x).2 = high := by
  rw [low_eq hg] at hl
  rw [high_eq hg] at hh
  have := keyLots_le (Y := Y)
  refine ⟨list_ext! (by rw [lowOf_len, hl]) fun i hi => ?_, list_ext! (by rw [highOf_len, hh]) fun i hi => ?_⟩
  · rw [lowOf_len] at hi
    by_cases c1 : i < 17 * Y.lots
    · obtain ⟨b, j, rfl⟩ := split_index c1
      exact lowOf_seed _ _ b j
    by_cases c2 : i < 17 * Y.lots + 17 * Y.shape.keyLots
    · obtain ⟨b, j, e⟩ := split_index (show i - 17 * Y.lots < 17 * Y.lots by omega)
      have hb : b.val < Y.shape.keyLots := by omega
      rw [show i = 17 * Y.lots + 17 * b.val + j.val by omega, lowOf_op _ _ b hb j]
      exact if_pos hb
    by_cases c3 : i < 17 * Y.lots + 17 * Y.shape.keyLots + 17
    · have := lowOf_master (holdingFrom Y low high x).1 (holdingFrom Y low high x).2 ⟨i - (17 * Y.lots + 17 * Y.shape.keyLots), by omega⟩
      rw [show i = 17 * Y.lots + 17 * Y.shape.keyLots + (i - (17 * Y.lots + 17 * Y.shape.keyLots)) by omega]
      exact this
    by_cases c4 : i < 17 * Y.lots + 17 * Y.shape.keyLots + 17 + 36 * Y.G.V
    · have hj : i - (17 * Y.lots + 17 * Y.shape.keyLots + 17) < 36 * Y.G.V := by omega
      rw [show i = 17 * Y.lots + 17 * Y.shape.keyLots + 17 + (i - (17 * Y.lots + 17 * Y.shape.keyLots + 17)) by omega, lowOf_rows _ _ hj,
        ← cut_get _ _ _ _ hj, ← rowVals_ofVals ok low _ (by omega)]
      rfl
    · have := lowOf_mask (holdingFrom Y low high x).1 (holdingFrom Y low high x).2
        ⟨i - (17 * Y.lots + 17 * Y.shape.keyLots + 17 + 36 * Y.G.V), by omega⟩
      rw [show i = 17 * Y.lots + 17 * Y.shape.keyLots + 17 + 36 * Y.G.V + (i - (17 * Y.lots + 17 * Y.shape.keyLots + 17 + 36 * Y.G.V)) by omega]
      exact this
  · rw [highOf_len] at hi
    by_cases c : i < Y.s.width * Y.lots
    · rw [← width_eq] at c
      obtain ⟨b, j, e⟩ := split_index c
      rw [e.trans (congrArg (· * b.val + j.val) width_eq)]; exact highOf_packed _ _ b j
    · have := highOf_mask (holdingFrom Y low high x).1 (holdingFrom Y low high x).2 ⟨i - Y.s.width * Y.lots, by omega⟩
      rw [show i = Y.s.width * Y.lots + (i - Y.s.width * Y.lots) by omega]
      exact this

end Refine.Freshet.Whole.Rows
