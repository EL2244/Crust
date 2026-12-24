import MoulinProg.CBase
/-! Rows of elements in arrays and byte strings; segments. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
theorem dimP : XP.dim = 8 := spec_fields.1.1
theorem isE_iff {a : Vec} {e : EP} : IsE XP a e ↔ a.size = 8 ∧ ∀ k, k < 8 → rd a k = (XP.coord e k).val := by
  rw [IsE, dimP]; rfl
section
variable {a b : Vec} {o n m : Nat} {f g : Nat → EP}
theorem RowsE.row (h : RowsE a n f) {k} (hk : k < n) : IsE XP (slice a (8 * k) 8) (f k) := isE_iff.2 ⟨size_slice (by have := h.1; omega), fun z hz => by
  rw [rd_slice_lt hz, h.2 _ (by omega), show (8 * k + z) / 8 = k by omega, show (8 * k + z) % 8 = z by omega]⟩
theorem RowsE.slice (h : RowsE a n f) {k} (hk : k + m ≤ n) : IsEs (slice a (8 * k) (8 * m)) m fun j => f (k + j) := ⟨size_slice (by have := h.1; omega), fun z hz => by
  rw [rd_slice_lt hz, h.2 _ (by omega), show (8 * k + z) / 8 = k + z / 8 by omega, show (8 * k + z) % 8 = z % 8 by omega]⟩
theorem RowsE.congr (h : RowsE a n f) (e : ∀ j, j < n → f j = g j) : RowsE a n g := ⟨h.1, fun z hz => by rw [h.2 z hz, e _ (by omega)]⟩
theorem RowsE.of_rows (hs : 8 * n ≤ a.size) (h : ∀ k, k < n → IsE XP (Lang.slice a (8 * k) 8) (f k)) : RowsE a n f := ⟨hs, fun z hz => by
  have := (isE_iff.1 (h (z / 8) (by omega))).2 (z % 8) (by omega)
  rwa [rd_slice_lt (by omega), show 8 * (z / 8) + z % 8 = z by omega] at this⟩
theorem IsEs.rows (h : IsEs a n f) : RowsE a n f := ⟨Nat.le_of_eq h.1.symm, h.2⟩
theorem IsEs.congr (h : IsEs a n f) (e : ∀ j, j < n → f j = g j) : IsEs a n g := ⟨h.1, fun z hz => by rw [h.2 z hz]; dsimp only; rw [e _ (by omega)]⟩
theorem WE.congr (h : WE a o n f) (e : ∀ j, j < n → f j = g j) : WE a o n g := ⟨h.1, fun z hz => by rw [h.2 z hz]; dsimp only; rw [e _ (by omega)]⟩
theorem WE.sub (h : WE a o n f) {k} (hk : k + m ≤ n) : WE a (o + 64 * k) m fun j => f (k + j) := ⟨by have := h.1; omega, fun z hz => by
  have := h.2 (8 * k + z) (by omega)
  dsimp only at this
  rw [show (8 * k + z) / 8 = k + z / 8 by omega, show (8 * k + z) % 8 = z % 8 by omega, show o + 8 * (8 * k + z) = o + 64 * k + 8 * z by omega] at this
  exact this⟩
theorem WE.keep (h : WE a o n f) (hs : b.size = a.size) (e : ∀ k, o ≤ k → k < o + 64 * n → rd b k = rd a k) : WE b o n f := ⟨by have := h.1; omega, fun z hz => by
  rw [← h.2 z hz]; exact le_same fun k hk => by rw [getD_toList, getD_toList, e _ (by omega) (by omega)]⟩
theorem WE.join (h : WE a o n f) (h' : WE a (o + 64 * n) m fun j => f (n + j)) : WE a o (n + m) f := ⟨by have := h'.1; omega, fun z hz => by
  by_cases c : z < 8 * n
  · exact h.2 z c
  · have := h'.2 (z - 8 * n) (by omega)
    rw [show o + 64 * n + 8 * (z - 8 * n) = o + 8 * z by omega] at this
    rw [this]
    show (XP.coord (f (n + (z - 8 * n) / 8)) ((z - 8 * n) % 8)).val = (XP.coord (f (z / 8)) (z % 8)).val
    rw [show n + (z - 8 * n) / 8 = z / 8 by omega, show (z - 8 * n) % 8 = z % 8 by omega]⟩
/-- Row k as j_ld reads it, and a row as j_st writes it. -/
theorem WE.row (h : WE a o n f) {k} (hk : k < n) : Wd 8 (slice a (o + 64 * k) 64) 0 8 (XP.coord (f k)) := ⟨by have := h.1; have : (slice a (o + 64 * k) 64).size = 64 := size_slice (by omega); omega, fun z hz => by
  have := h.2 (8 * k + z) (by omega)
  dsimp only at this
  rw [show (8 * k + z) / 8 = k by omega, show (8 * k + z) % 8 = z by omega] at this
  rw [le_slice (by omega), ← this, show o + 64 * k + (0 + 8 * z) = o + 8 * (8 * k + z) by omega]⟩
theorem WE.put {s : Vec} {e : EP} (h : Wd 8 s 0 8 (XP.coord e)) (hs : s.size = 64) (ha : o + 64 ≤ a.size) : WE (splice a o s) o 1 fun _ => e := ⟨by rw [size_splice]; omega, fun z hz => by
  show _ = (XP.coord e (z % 8)).val
  rw [show z % 8 = z by omega, ← h.2 z (by omega)]
  exact le_same fun k hk => by
    rw [getD_toList, getD_toList, show o + 8 * z + k = o + (0 + 8 * z + k) by omega, rd_splice_add (by omega) (by omega)]⟩
/-- Words that are read as elements. -/
theorem WE.of_w8 {u : Nat → FP} (h : W8 a o (8 * n) u) : WE a o n fun j => eltAt XP u (8 * j) := ⟨h.1, fun z hz => by
  rw [h.2 z hz]
  show _ = (XP.coord (eltAt XP u (8 * (z / 8))) (z % 8)).val
  rw [eltAt, XP.coord_ofCoords _ _ (by rw [dimP]; omega), show 8 * (z / 8) + z % 8 = z by omega]⟩
theorem But.refl {p} (h : Bnd a 256) : But p a a := ⟨rfl, h, fun _ _ => rfl⟩
theorem But.trans {p c} (h : But p a b) (h' : But p b c) : But p a c := ⟨h'.size.trans h.size, h'.bnd, fun n hn => (h'.same n hn).trans (h.same n hn)⟩
theorem But.mono {p p'} (h : But p a b) (e : ∀ k, p k → p' k) : But p' a b := ⟨h.size, h.bnd, fun n hn => h.same n fun c => hn (e n c)⟩
theorem But.splice {s : Vec} (ha : Bnd a 256) (hs : Bnd s 256) (h : o + s.size ≤ a.size) : But (Ico o (o + s.size)) a (splice a o s) := ⟨size_splice, ha.splice hs, fun n hn => rd_splice_out (by unfold Ico at hn; omega)⟩
theorem flat_coords (f : Nat → EP) (n : Nat) : (List.range n).flatMap (fun j => coords XP (f j)) = tab (8 * n) fun z => XP.coord (f (z / 8)) (z % 8) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [flatMap_range_succ, ih, coords, dimP, tab, tab, tab, show 8 * (n + 1) = 8 * n + 8 by omega, List.range_add, List.map_append, List.map_map]
    congr 1
    refine List.map_congr_left fun k hk => ?_
    have := List.mem_range.1 hk
    show _ = XP.coord (f ((8 * n + k) / 8)) ((8 * n + k) % 8)
    rw [show (8 * n + k) / 8 = n by omega, show (8 * n + k) % 8 = k by omega]
end
theorem segRows_append (l l' : List (Nat × Nat)) (b : Nat) : segRows (l ++ l') b = segRows l b ++ segRows l' (b + (l.map (·.1)).sum) := by
  induction l generalizing b with
  | nil => simp [segRows]
  | cons s l ih => simp only [List.cons_append, segRows, ih, List.append_assoc, List.map_cons, List.sum_cons, Nat.add_assoc]
theorem block_length (n k b : Nat) : ((List.range n).flatMap fun r => List.replicate k (b + r + 1)).length = n * k := by
  induction n with
  | zero => simp
  | succ n ih => rw [flatMap_range_succ, List.length_append, ih, List.length_replicate, Nat.succ_mul]
theorem block_getD (n k b t : Nat) (h : t < n * k) : ((List.range n).flatMap fun r => List.replicate k (b + r + 1)).getD t 0 = b + t / k + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [flatMap_range_succ, List.getD_eq_getElem?_getD]
    rw [Nat.succ_mul] at h
    by_cases c : t < n * k
    · rw [List.getElem?_append_left (by rw [block_length]; exact c), ← List.getD_eq_getElem?_getD, ih c]
    · rw [List.getElem?_append_right (by rw [block_length]; omega), block_length, List.getElem?_replicate, if_pos (by omega),
        show t / k = n from Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)]
      rfl
theorem block_sorted (n k b : Nat) : ((List.range n).flatMap fun r => List.replicate k (b + r + 1)).Pairwise (· ≤ ·) ∧
    ∀ x ∈ (List.range n).flatMap fun r => List.replicate k (b + r + 1), b < x ∧ x ≤ b + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [flatMap_range_succ]
    refine ⟨List.pairwise_append.2 ⟨ih.1, List.pairwise_replicate.2 (.inr (Nat.le_refl _)), fun x hx y hy => ?_⟩, fun x hx => ?_⟩
    · have := ih.2 x hx; rw [List.eq_of_mem_replicate hy]; omega
    · rcases List.mem_append.1 hx with c | c
      · have := ih.2 x c; omega
      · rw [List.eq_of_mem_replicate c]; omega
theorem segRows_sorted (l : List (Nat × Nat)) (b : Nat) : (segRows l b).Pairwise (· ≤ ·) ∧ ∀ x ∈ segRows l b, b < x ∧ x ≤ b + (l.map (·.1)).sum := by
  induction l generalizing b with
  | nil => simp [segRows]
  | cons s l ih =>
    have h := block_sorted s.1 s.2 b
    have k := ih (b + s.1)
    rw [segRows, List.map_cons, List.sum_cons]
    refine ⟨List.pairwise_append.2 ⟨h.1, k.1, fun x hx y hy => ?_⟩, fun x hx => ?_⟩
    · have := h.2 x hx; have := k.2 y hy; omega
    · rcases List.mem_append.1 hx with c | c
      · have := h.2 x c; omega
      · have := k.2 x c; omega
theorem segRows_length (l : List (Nat × Nat)) (b : Nat) : (segRows l b).length = (l.map fun s => s.1 * s.2).sum := by
  induction l generalizing b with
  | nil => rfl
  | cons s l ih => rw [segRows, List.length_append, block_length, ih, List.map_cons, List.sum_cons]
theorem segRows_mono (l : List (Nat × Nat)) {s t : Nat} (h : s ≤ t) (ht : t < (segRows l 0).length) :
    (segRows l 0).getD s 0 ≤ (segRows l 0).getD t 0 ∧ (segRows l 0).getD t 0 ≤ (l.map (·.1)).sum := by
  have k := segRows_sorted l 0
  have hs : s < (segRows l 0).length := by omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, List.getElem?_eq_getElem ht]
  refine ⟨?_, by have := k.2 _ (List.getElem_mem ht); simpa using this.2⟩
  by_cases c : s = t
  · subst c; exact Nat.le_refl _
  · exact List.pairwise_iff_getElem.1 k.1 s t hs ht (by omega)
theorem segRows_eq' (l : List (Nat × Nat)) : ∀ (g : Nat → Nat) (n b : Nat), (List.range n).map g = (l.flatMap fun s => List.replicate s.1 s.2) →
    (List.range n).flatMap (fun k => List.replicate (g k) (b + k + 1)) = segRows l b := by
  induction l with
  | nil => intro g n b h; have : n = 0 := by simpa using h
           subst this; rfl
  | cons s l ih =>
    intro g n b h
    rw [List.flatMap_cons] at h
    have e : s.1 ≤ n := by have := congrArg List.length h; simp only [List.length_map, List.length_range, List.length_append, List.length_replicate] at this; omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le e
    rw [List.range_add, List.map_append] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    rw [List.map_map] at h2
    rw [List.range_add, List.flatMap_append, segRows, ← ih _ m (b + s.1) h2, List.flatMap_map]
    congr 1
    · refine Basics.flatMap_congr fun k hk => ?_
      rw [List.eq_of_mem_replicate (h1 ▸ List.mem_map_of_mem hk : g k ∈ List.replicate s.1 s.2)]
    · refine Basics.flatMap_congr fun k _ => ?_
      simp only [Function.comp, Nat.add_assoc]
/-- The numbers of the relations of a list whose relation k has g k products. -/
theorem segRows_eq (l : List (Nat × Nat)) (g : Nat → Nat) (n : Nat)
    (h : (List.range n).map g = l.flatMap fun s => List.replicate s.1 s.2) :
    (List.range n).flatMap (fun k => List.replicate (g k) (k + 1)) = segRows l 0 := by
  rw [← segRows_eq' l g n 0 h]; simp only [Nat.zero_add]
theorem SegOk.nil {q : Vec} (hs : q.size = 128) (h : rd q 12 = 0 ∧ rd q 13 = 0 ∧ rd q 14 = 0) : SegOk q [] := ⟨hs, by rw [h.1]; exact Nat.le_refl _, h.2.1, h.2.2, by omega, fun _ => h.2.1, fun s k => by omega⟩
theorem SegOk.keep {q q' : Vec} {l} (h : SegOk q l) (hs : q'.size = 128) (e : ∀ k, 12 ≤ k → rd q' k = rd q k) : SegOk q' l := by
  have e12 := e 12 (by omega); have e13 := e 13 (by omega); have e14 := e 14 (by omega)
  refine ⟨hs, e12 ▸ h.cnt, e13 ▸ h.prods, e14 ▸ h.rels, ?_, ?_, fun s k => ?_⟩
  · rw [e12, e 16 (by omega)]; exact h.first
  · rw [e12, e13]; exact h.none
  · rw [e12] at k
    rw [e12, e13, e14, e (80 + s) (by omega), e (16 + s) (by omega), e (48 + s) (by omega), e (16 + (s + 1)) (by omega)]
    exact h.step s k
end Threshold.JPf
