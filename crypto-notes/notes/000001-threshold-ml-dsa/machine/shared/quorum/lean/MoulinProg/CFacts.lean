import MoulinProg.CBase
/-! Rows of elements in arrays and byte strings; segments. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
theorem dimP : XP.dim = 12 := spec_fields.1.1
theorem isE_iff {a : Vec} {e : EP} : IsE XP a e ↔ a.size = 12 ∧ ∀ k, k < 12 → rd a k = (XP.coord e k).val := by
  rw [IsE, dimP]; rfl
section
variable {a b : Vec} {o n m : Nat} {f g : Nat → EP}
theorem RowsE.row (h : RowsE a n f) {k} (hk : k < n) : IsE XP (slice a (12 * k) 12) (f k) := isE_iff.2 ⟨size_slice (by have := h.1; omega), fun z hz => by
  rw [rd_slice_lt hz, h.2 _ (by omega), show (12 * k + z) / 12 = k by omega, show (12 * k + z) % 12 = z by omega]⟩
theorem RowsE.slice (h : RowsE a n f) {k} (hk : k + m ≤ n) : IsEs (slice a (12 * k) (12 * m)) m fun j => f (k + j) := ⟨size_slice (by have := h.1; omega), fun z hz => by
  rw [rd_slice_lt hz, h.2 _ (by omega), show (12 * k + z) / 12 = k + z / 12 by omega, show (12 * k + z) % 12 = z % 12 by omega]⟩
theorem RowsE.congr (h : RowsE a n f) (e : ∀ j, j < n → f j = g j) : RowsE a n g := ⟨h.1, fun z hz => by rw [h.2 z hz, e _ (by omega)]⟩
theorem RowsE.of_rows (hs : 12 * n ≤ a.size) (h : ∀ k, k < n → IsE XP (Lang.slice a (12 * k) 12) (f k)) : RowsE a n f := ⟨hs, fun z hz => by
  have := (isE_iff.1 (h (z / 12) (by omega))).2 (z % 12) (by omega)
  rwa [rd_slice_lt (by omega), show 12 * (z / 12) + z % 12 = z by omega] at this⟩
theorem IsEs.rows (h : IsEs a n f) : RowsE a n f := ⟨Nat.le_of_eq h.1.symm, h.2⟩
theorem IsEs.congr (h : IsEs a n f) (e : ∀ j, j < n → f j = g j) : IsEs a n g := ⟨h.1, fun z hz => by rw [h.2 z hz]; dsimp only; rw [e _ (by omega)]⟩
theorem WE.congr (h : WE a o n f) (e : ∀ j, j < n → f j = g j) : WE a o n g := ⟨h.1, fun z hz => by rw [h.2 z hz]; dsimp only; rw [e _ (by omega)]⟩
theorem WE.sub (h : WE a o n f) {k} (hk : k + m ≤ n) : WE a (o + 96 * k) m fun j => f (k + j) := ⟨by have := h.1; omega, fun z hz => by
  have := h.2 (12 * k + z) (by omega)
  dsimp only at this
  rw [show (12 * k + z) / 12 = k + z / 12 by omega, show (12 * k + z) % 12 = z % 12 by omega, show o + 8 * (12 * k + z) = o + 96 * k + 8 * z by omega] at this
  exact this⟩
theorem WE.keep (h : WE a o n f) (hs : b.size = a.size) (e : ∀ k, o ≤ k → k < o + 96 * n → rd b k = rd a k) : WE b o n f := ⟨by have := h.1; omega, fun z hz => by
  rw [← h.2 z hz]; exact le_same fun k hk => by rw [getD_toList, getD_toList, e _ (by omega) (by omega)]⟩
theorem WE.join (h : WE a o n f) (h' : WE a (o + 96 * n) m fun j => f (n + j)) : WE a o (n + m) f := ⟨by have := h'.1; omega, fun z hz => by
  by_cases c : z < 12 * n
  · exact h.2 z c
  · have := h'.2 (z - 12 * n) (by omega)
    rw [show o + 96 * n + 8 * (z - 12 * n) = o + 8 * z by omega] at this
    rw [this]
    show (XP.coord (f (n + (z - 12 * n) / 12)) ((z - 12 * n) % 12)).val = (XP.coord (f (z / 12)) (z % 12)).val
    rw [show n + (z - 12 * n) / 12 = z / 12 by omega, show (z - 12 * n) % 12 = z % 12 by omega]⟩
/-- Row k as j_ld reads it, and a row as j_st writes it. -/
theorem WE.row (h : WE a o n f) {k} (hk : k < n) : Wd 8 (slice a (o + 96 * k) 96) 0 12 (XP.coord (f k)) := ⟨by have := h.1; have : (slice a (o + 96 * k) 96).size = 96 := size_slice (by omega); omega, fun z hz => by
  have := h.2 (12 * k + z) (by omega)
  dsimp only at this
  rw [show (12 * k + z) / 12 = k by omega, show (12 * k + z) % 12 = z by omega] at this
  rw [le_slice (by omega), ← this, show o + 96 * k + (0 + 8 * z) = o + 8 * (12 * k + z) by omega]⟩
theorem WE.put {s : Vec} {e : EP} (h : Wd 8 s 0 12 (XP.coord e)) (hs : s.size = 96) (ha : o + 96 ≤ a.size) : WE (splice a o s) o 1 fun _ => e := ⟨by rw [size_splice]; omega, fun z hz => by
  show _ = (XP.coord e (z % 12)).val
  rw [show z % 12 = z by omega, ← h.2 z (by omega)]
  exact le_same fun k hk => by
    rw [getD_toList, getD_toList, show o + 8 * z + k = o + (0 + 8 * z + k) by omega, rd_splice_add (by omega) (by omega)]⟩
/-- Words that are read as elements. -/
theorem WE.of_w8 {u : Nat → FP} (h : W8 a o (12 * n) u) : WE a o n fun j => eltAt XP u (12 * j) := ⟨h.1, fun z hz => by
  rw [h.2 z hz]
  show _ = (XP.coord (eltAt XP u (12 * (z / 12))) (z % 12)).val
  rw [eltAt, XP.coord_ofCoords _ _ (by rw [dimP]; omega), show 12 * (z / 12) + z % 12 = z by omega]⟩
theorem But.refl {p} (h : Bnd a 256) : But p a a := ⟨rfl, h, fun _ _ => rfl⟩
theorem But.trans {p c} (h : But p a b) (h' : But p b c) : But p a c := ⟨h'.size.trans h.size, h'.bnd, fun n hn => (h'.same n hn).trans (h.same n hn)⟩
theorem But.mono {p p'} (h : But p a b) (e : ∀ k, p k → p' k) : But p' a b := ⟨h.size, h.bnd, fun n hn => h.same n fun c => hn (e n c)⟩
theorem But.splice {s : Vec} (ha : Bnd a 256) (hs : Bnd s 256) (h : o + s.size ≤ a.size) : But (Ico o (o + s.size)) a (splice a o s) := ⟨size_splice, ha.splice hs, fun n hn => rd_splice_out (by unfold Ico at hn; omega)⟩
theorem flat_coords (f : Nat → EP) (n : Nat) : (List.range n).flatMap (fun j => coords XP (f j)) = tab (12 * n) fun z => XP.coord (f (z / 12)) (z % 12) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [flatMap_range_succ, ih, coords, dimP, tab, tab, tab, show 12 * (n + 1) = 12 * n + 12 by omega, List.range_add, List.map_append, List.map_map]
    congr 1
    refine List.map_congr_left fun k hk => ?_
    have := List.mem_range.1 hk
    show _ = XP.coord (f ((12 * n + k) / 12)) ((12 * n + k) % 12)
    rw [show (12 * n + k) / 12 = n by omega, show (12 * n + k) % 12 = k by omega]
end
theorem SegOk.nil {q : Vec} (hs : q.size = 128) (h : rd q 12 = 0 ∧ rd q 13 = 0 ∧ rd q 14 = 0) : SegOk q [] :=
  ⟨hs, h.1, h.2.1, h.2.2, fun _ k => absurd k (Nat.not_lt_zero _)⟩
theorem SegOk.keep {q q' : Vec} {l} (h : SegOk q l) (hs : q'.size = 128) (e : ∀ k, 12 ≤ k → rd q' k = rd q k) : SegOk q' l :=
  ⟨hs, (e 12 (by omega)).trans h.cnt, (e 13 (by omega)).trans h.prods, (e 14 (by omega)).trans h.rels, fun s k => by
    rw [e _ (by omega), e _ (by omega)]; exact h.seg s k⟩
end Threshold.JPf
