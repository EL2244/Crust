import Refine.GlazeLasting.Proof.Code.Sums
/-! # Tables: erase, row, dot and encode -/
noncomputable section
namespace Refine.GlazeLasting.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Finset
open Refine.Moulin (secret_deref secret_deref_mut secret_new)

theorem cell_lt {c r n m : ℕ} (hc : c < m) (hr : r < n) : c * n + r < m * n :=
  (Nat.add_lt_add_left hr _).trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc)
theorem cell_inj {c r c' r' n : ℕ} (hr : r < n) (hr' : r' < n) (e : c * n + r = c' * n + r') : c = c' ∧ r = r' := by
  have a := congrArg (· / n) e; have b := congrArg (· % n) e
  simp only [Nat.mul_comm _ n, Nat.mul_add_div (show 0 < n by omega), Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr', Nat.mul_add_mod,
    Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr', Nat.add_zero] at a b
  exact ⟨a, b⟩
/-- The list has 31 n cells, and cell (c, r) meets P. -/
def Cells {α : Type} [Inhabited α] (x : List α) (n : ℕ) (P : ℕ → ℕ → α → Prop) : Prop :=
  x.length = 31 * n ∧ ∀ c < 31, ∀ r < n, P c r x[c * n + r]!
theorem Cells.set {α : Type} [Inhabited α] {x : List α} {n P P'} (h : Cells x n P) {c r : ℕ} (hc : c < 31) (hr : r < n) {a : α} (ha : P' c r a)
    (e : ∀ c' < 31, ∀ r' < n, ¬ (c' = c ∧ r' = r) → ∀ y, P c' r' y → P' c' r' y) : Cells (x.set (c * n + r) a) n P' := by
  refine ⟨by simp [h.1], fun c' hc' r' hr' => ?_⟩
  rw [get_set]
  by_cases s : c' = c ∧ r' = r
  · rw [if_pos ⟨by rw [s.1, s.2], h.1 ▸ cell_lt hc hr⟩, s.1, s.2]; exact ha
  · rw [if_neg fun k => s (cell_inj hr' hr k.1)]; exact e c' hc' r' hr' s _ (h.2 c' hc' r' hr')
theorem Cells.mono {α : Type} [Inhabited α] {x : List α} {n P P'} (h : Cells x n P) (e : ∀ c < 31, ∀ r < n, ∀ y, P c r y → P' c r y) :
    Cells x n P' := ⟨h.1, fun c hc r hr => e c hc r hr _ (h.2 c hc r hr)⟩
variable [L : Arith.Laws]

theorem erase_ok (t T) (r : Usize) (h : IsTable t T) (hr : r.val < T.length) : code.Table.erase t r ⦃ t' => IsTable t' (T.set r.val 0) ⦄ := by
  unfold code.Table.erase code.Table.erase_loop
  refine index_loop _ (fun k (s : code.Table) => s.rows = t.rows ∧ Cells s.data.val T.length fun c r' y => ∀ hc : c < 31,
    IsZ y (if r' = r.val ∧ c < k then 0 else T[r']! ⟨c, hc⟩)) _ _ _ _ (by simp) ⟨rfl, h.2.1, fun c hc r' hr' _ => by simpa using h.2.2 ⟨c, hc⟩ r' hr'⟩ ?_ ?_
  · rintro c it it' s hc en ⟨e, hs⟩
    have hc : c.val < 31 := by simpa using hc
    have lt := cell_lt hc hr
    have l := hs.1
    have rows : s.rows.val = T.length := e ▸ h.1
    have big : s.data.val.length ≤ Usize.max := s.data.property
    unfold code.Table.erase_loop.body
    simp only [en, bind_tc_ok, secret_deref_mut]
    step as ⟨i, ei⟩
    rw [rows] at ei
    step as ⟨i1, e1⟩
    step as ⟨_, back, _, eb⟩
    refine ⟨_, rfl, e, ?_⟩
    simp only [eb, alloc.vec.Vec.set_val_eq, e1, ei]
    refine hs.set hc hr (fun _ => by simpa using L.zero) fun c' _ r' _ ne y hy k => ?_
    simp only [show (r' = r.val ∧ c' < c.val + 1) ↔ (r' = r.val ∧ c' < c.val) by omega]; exact hy k
  · rintro it it' s en ⟨e, hs⟩
    unfold code.Table.erase_loop.body
    simp only [en, bind_tc_ok]
    refine spec_ok _ |>.2 ⟨_, rfl, by simp [e, h.1], by simpa using hs.1, fun c r' hr' => ?_⟩
    rw [List.length_set] at hr' ⊢
    have := hs.2 c c.2 r' hr' c.2
    rw [get_set]
    by_cases k : r' = r.val
    · rw [if_pos ⟨k, hr⟩]; rwa [if_pos ⟨k, by simp⟩] at this
    · rw [if_neg (by tauto)]; rwa [if_neg (by tauto)] at this

omit L in
theorem row_ok (t T) (r : Usize) (h : IsTable t T) (hr : r.val < T.length) : code.Table.row t r ⦃ a => IsCols a T[r.val]! ⦄ := by
  unfold code.Table.row code.Table.row_loop
  refine spec_mono (fill_loop _ (fun c z => ∀ hc : c < 31, IsZ z (T[r.val]! ⟨c, hc⟩)) 0#usize params.COLUMNS _ (by simp) (by simp) ?_ ?_) ?_
  · intro c it it' o _ hc en _ _
    have hc : c.val < 31 := by simpa using hc
    have lt := cell_lt hc hr
    have l := h.2.1
    have rows := h.1
    have big : t.data.val.length ≤ Usize.max := t.data.property
    unfold code.Table.row_loop.body
    simp only [en, bind_tc_ok, secret_deref]
    step as ⟨i, ei⟩
    rw [rows] at ei
    step as ⟨i1, e1⟩
    step as ⟨z, ez⟩
    step as ⟨a, ea⟩
    refine ⟨z, fun _ => ?_, by rw [ea]⟩
    rw [ez, ← getElem!_pos t.data.val i1.val (by omega), e1, ei]
    exact h.2.2 ⟨c, hc⟩ r hr
  · intro it it' a en
    unfold code.Table.row_loop.body
    simp [en]
  · exact fun a ⟨h1, _⟩ => .of_get fun c => h1 c (by simp) (by simp) c.2

omit L in
/-- A stretch of one column. -/
theorem column {t T} (h : IsTable t T) (c : Fin 31) {first n a b : ℕ} (fit : first + n ≤ T.length) (ha : a = c.val * T.length + first) (hb : b = a + n) :
    AreZ (t.data.val.slice a b) ((List.range n).map fun r => T[first + r]! c) := by
  have top : b ≤ t.data.val.length := by
    have : (c.val + 1) * T.length ≤ 31 * T.length := Nat.mul_le_mul_right _ c.2
    rw [h.2.1]; rw [Nat.add_mul] at this; omega
  refine .of_fun (by simp [List.slice]; omega) fun r hr => ?_
  rw [List.getElem!_slice _ _ _ _ ⟨top, by omega⟩, ha, Nat.add_assoc]
  exact h.2.2 c _ (by omega)
omit L in
theorem range_get {α : Type} [Inhabited α] (f : ℕ → α) {n i : ℕ} (h : i < n) : ((List.range n).map f)[i]! = f i := by
  rw [getElem!_pos _ i (by simpa using h)]; simp

theorem dot_ok (w W t V) (first : Usize) (hw : IsTable w W) (ht : IsTable t V) (fit : first.val + W.length ≤ V.length) (few : W.length ≤ 2 ^ 22) :
    code.dot w t first ⦃ a => IsCols a (dot W V first.val) ⦄ := by
  unfold code.dot code.dot_loop
  refine spec_mono (fill_loop _ (fun c z => ∀ hc : c < 31, IsZ z (dot W V first.val ⟨c, hc⟩)) 0#usize params.COLUMNS _ (by simp) (by simp) ?_ ?_) ?_
  · intro c it it' o _ hc en _ _
    have hc : c.val < 31 := by simpa using hc
    have l := ht.2.1; have l' := hw.2.1; have rows := ht.1; have rows' := hw.1
    have big : t.data.val.length ≤ Usize.max := t.data.property
    have big' : w.data.val.length ≤ Usize.max := w.data.property
    have m1 : (c.val + 1) * V.length ≤ 31 * V.length := Nat.mul_le_mul_right _ hc
    have m2 : (c.val + 1) * W.length ≤ 31 * W.length := Nat.mul_le_mul_right _ hc
    have m3 := Nat.add_mul c.val 1 V.length; have m4 := Nat.add_mul c.val 1 W.length
    unfold code.dot_loop.body
    simp only [en, bind_tc_ok, secret_deref]
    have f1 : c.val * t.rows.val ≤ Usize.max := by rw [rows]; omega
    step as ⟨i, ei⟩
    rw [rows] at ei
    step as ⟨a, ea⟩
    have f2 : c.val * w.rows.val ≤ Usize.max := by rw [rows']; omega
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have f3 : i2.val * w.rows.val ≤ Usize.max := by rw [rows', e2]; omega
    step as ⟨i3, e3⟩
    rw [rows'] at e1 e3; rw [e2] at e3
    step as ⟨s1, es1, ls1⟩
    step as ⟨i4, e4⟩
    step as ⟨s2, es2, ls2⟩
    have h1 := column hw ⟨c, hc⟩ (first := 0) (n := W.length) (a := i1.val) (b := i3.val) (by omega) e1 (by omega)
    have h2 := column ht ⟨c, hc⟩ (first := first.val) (n := W.length) (a := a.val) (b := i4.val) fit (by rw [ea, ei]) (by omega)
    step with L.dot s1 s2 (es1 ▸ h1) (es2 ▸ h2) (by omega) (by omega) as ⟨z, ez⟩
    step as ⟨o1, eo⟩
    refine ⟨z, fun _ => ez.congr ?_, by rw [eo]⟩
    rw [dot, Finset.sum_apply, show s1.length = W.length by omega]
    exact sum_congr rfl fun r hr => by rw [range_get _ (mem_range.1 hr), range_get _ (mem_range.1 hr), Nat.zero_add]; rfl
  · intro it it' a en
    unfold code.dot_loop.body
    simp [en]
  · exact fun a ⟨h1, _⟩ => .of_get fun c => h1 c (by simp) (by simp) c.2

omit L in
theorem zeros_spec (z : zq.Zq) (n : Usize) : alloc.vec.from_elem zq.Zq.Insts.CoreCloneClone z n ⦃ r => r.val = List.replicate n.val z ⦄ := by
  step as ⟨r, hr⟩
  all_goals first | assumption | rfl
theorem encode_row {t} (et : code.FROM_ROW = ok t) (ht : Sized 12#usize 31#usize t) (n r : Usize) (hr : r.val < n.val) (s : alloc.vec.Vec zq.Zq)
    (row : Std.Array zq.Zq 12#usize) {u} (hu : Turned 12#usize row u) (T : ℕ → Cols) (e : T r.val = atCols (through 1 12 u))
    (h : Cells s.val n.val fun c r' y => r' < r.val → ∀ hc : c < 31, IsZ y (T r' ⟨c, hc⟩)) :
    code.encode_loop0_loop0 ⟨0#usize, params.COLUMNS⟩ n s r row ⦃ (s' : alloc.vec.Vec zq.Zq) =>
      Cells s'.val n.val fun c r' y => r' < r.val + 1 → ∀ hc : c < 31, IsZ y (T r' ⟨c, hc⟩) ⦄ := by
  unfold code.encode_loop0_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec zq.Zq) => Cells s.val n.val fun c r' y => r' < r.val ∨ (r' = r.val ∧ c < k) → ∀ hc : c < 31, IsZ y (T r' ⟨c, hc⟩))
    _ _ _ _ (by simp) (h.mono fun c _ r' _ y hy k => hy (by simpa using k)) ?_ ?_
  · intro c it it' s hc en hs
    have hc : c.val < 31 := by simpa using hc
    have lt := cell_lt hc hr
    have l := hs.1
    have big : s.val.length ≤ Usize.max := s.property
    have lt' : t.val.length = 31 := by simpa using t.property
    unfold code.encode_loop0_loop0.body
    simp only [en, bind_tc_ok, secret_deref, secret_deref_mut, et]
    step as ⟨a2, ea⟩
    step with weighed_spec row a2 (w := fun j => wt 12 (j + 1) (13 + c.val)) (by simp) hu (fun j hj => by
      rw [ea, ← getElem!_pos t.val c.val (by omega), ht _ (by simpa using hc) j hj]; rfl) (fun j hj => row_small _ hc j hj) as ⟨z, ez⟩
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    step as ⟨_, back, _, eb⟩
    refine ⟨_, rfl, ?_⟩
    simp only [eb, alloc.vec.Vec.set_val_eq, e1, ei]
    exact hs.set hc hr (fun _ _ => by rw [e, row_eval]; exact ez) fun c' _ r' _ ne y hy k => hy (by omega)
  · intro it it' s en hs
    unfold code.encode_loop0_loop0.body
    simp only [en, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs.mono fun c hc r' _ y hy k => hy (by simp; omega)⟩

theorem encode_ok (x : Slice zq.Zq) (v) (h : AreZ x.val v) (few : v.length ≤ 2 ^ 24) : code.encode x ⦃ t => IsTable t (encode v) ⦄ := by
  have hl := h.length
  have big := usize_big
  obtain ⟨t, et, ht⟩ := from_row
  unfold code.encode code.Table.zero code.encode_loop0
  have w := width_val; have cv := columns_val
  step as ⟨n, en⟩
  have en : n.val = (v.length + 11) / 12 := by rw [en, w]; simp [hl]
  step as ⟨i, ei⟩
  step with zeros_spec as ⟨z, ez⟩
  simp only [secret_new, bind_tc_ok]
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec zq.Zq) => Cells s.val n.val fun c r y => r < k → ∀ hc : c < 31, IsZ y ((encode v).getD r 0 ⟨c, hc⟩))
    (fun (s : alloc.vec.Vec zq.Zq) => Cells s.val n.val fun c r y => r < n.val → ∀ hc : c < 31, IsZ y ((encode v).getD r 0 ⟨c, hc⟩)) _ _ _ (by simp)
    ⟨by rw [ez, List.length_replicate, ei, cv], fun _ _ _ _ k => by simp at k⟩ ?_ ?_) fun s hs => ?_
  · intro r it it' s hr e hs
    unfold code.encode_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨i1, e1⟩
    refine spec_bind (show _ ⦃ (y : Usize) => y.val = min v.length (12 * (r.val + 1)) ⦄ from ?_) fun y ey => ?_
    · split
      · next c => have : i1.val = n.val := by rw [c]
                  simp only [spec_ok, Slice.len_val, Slice.length]; omega
      · next c =>
        have : i1.val ≠ n.val := fun k => c (UScalar.eq_of_val_eq k)
        step as ⟨i2, e2⟩
        step as ⟨i3, e3⟩
        rw [e3, w]; omega
    step as ⟨i2, e2⟩
    rw [w] at e2
    step as ⟨s1, es, ls⟩
    have h1 : AreZ s1.val ((v.drop i2.val).take (y.val - i2.val)) := by rw [es]; exact (h.drop _).take _
    step with signed_spec 12#usize s1 (v := v.drop (12 * r.val)) h1 (by simp; omega) (fun j hj => by
      have hj : j < 12 := hj
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, e2]
      split
      · rfl
      · rw [List.getElem?_eq_none (by omega)]) as ⟨row, hrow⟩
    step with encode_row et ht n r hr s row hrow (fun r => (encode v).getD r 0) (encode_get v _) hs as ⟨s2, hs2⟩
    exact ⟨_, rfl, hs2⟩
  · intro it it' s e hs
    unfold code.encode_loop0.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs⟩
  · simp only [spec_ok]
    refine ⟨by simp [en], by simpa [en] using hs.1, fun c r hr => ?_⟩
    rw [encode_length, ← en] at hr ⊢
    rw [bang_getD]; exact hs.2 c c.2 r hr hr c.2
end Refine.GlazeLasting.Code
