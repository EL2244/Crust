import Refine.MoulinUnaided.Proof.Ring.NttWords
/-! # src/ring/ntt.rs: loops over quarters, halves and blocks -/
noncomputable section
namespace Refine.MoulinUnaided.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset
open ring.ntt

/-- The places below i meet Q, and the others are those of l₀. -/
def Done (Q : ℕ → U64 → Prop) (l₀ : List U64) (i : ℕ) (l : List U64) : Prop :=
  l.length = l₀.length ∧ (∀ n < i, Q n l[n]!) ∧ ∀ n, i ≤ n → l[n]! = l₀[n]!
variable {Q : ℕ → U64 → Prop} {l₀ : List U64}
theorem Done.start : Done Q l₀ 0 l₀ := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
theorem slice_at (s : Slice U64) (i : Usize) (h : i.val < s.val.length) : Slice.index_usize s i = ok s.val[i.val]! := by
  obtain ⟨y, e, hy⟩ := spec_imp_exists (Slice.index_usize_spec s i h)
  rw [e, hy, getElem!_pos]
theorem slice_put (s : Slice U64) (i : Usize) (v : U64) (h : i.val < s.val.length) : Slice.update s i v = ok (s.set i v) := by
  obtain ⟨y, e, hy⟩ := spec_imp_exists (Slice.update_spec s i v h)
  rw [e, hy]
theorem Done.set {s : Slice U64} {i : Usize} (h : Done Q l₀ i.val s.val) (hi : i.val < l₀.length) {v : U64} (hv : Q i.val v) :
    Done Q l₀ (i.val + 1) (s.set i v).val := by
  have := h.1
  refine ⟨by simp [h.1], fun n hn => ?_, fun n hn => ?_⟩
  · by_cases e : n = i.val
    · subst e; simpa [Slice.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set, show i.val < s.val.length by omega] using hv
    · have := h.2.1 n (by omega)
      simpa [Slice.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set, Ne.symm e] using this
  · have := h.2.2 n (by omega)
    simpa [Slice.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set, show i.val ≠ n by omega] using this
/-- Writing back a stretch of s places. -/
theorem Done.put {l t : List U64} {i s : ℕ} (h : Done Q l₀ i l) (hi : i + s ≤ l₀.length) (ht : t.length = s)
    (hv : ∀ j < s, Q (i + j) t[j]!) : Done Q l₀ (i + s) (l.setSlice! i t) := by
  have := h.1
  refine ⟨by simp [h.1], fun n hn => ?_, fun n hn => ?_⟩
  · by_cases e : n < i
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ e]; exact h.2.1 n e
    · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩]
      have := hv (n - i) (by omega)
      rwa [show i + (n - i) = n by omega] at this
  · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega)]; exact h.2.2 n (by omega)
theorem Done.read {l : List U64} {i s j : ℕ} (h : Done Q l₀ i l) (hi : i + s ≤ l₀.length) (hj : j < s) :
    (l.slice i (i + s))[j]! = l₀[i + j]! := by
  rw [List.getElem!_slice _ _ _ _ ⟨h.1 ▸ hi, by omega⟩]; exact h.2.2 _ (by omega)
theorem get_append (a b : List U64) (n : ℕ) : (a ++ b)[n]! = if n < a.length then a[n]! else b[n - a.length]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append]; split_ifs <;> rfl
theorem get_take (a : List U64) {k n : ℕ} (h : n < k) : (a.take k)[n]! = a[n]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_take, h]
theorem get_drop (a : List U64) (k n : ℕ) : (a.drop k)[n]! = a[k + n]! := by simp [List.getElem!_eq_getElem?_getD]

/-- Borrowing places i to i + s. -/
theorem borrow {β : Type} (a : Slice U64) (i j : Usize) {s : ℕ} (hj : j.val = i.val + s) (hl : j.val ≤ a.val.length)
    {k : Slice U64 × (Slice U64 → Slice U64) → Result β} {post : β → Prop}
    (h : ∀ x back, x.val = a.val.slice i.val (i.val + s) → x.val.length = s → (∀ y, (back y).val = a.val.setSlice! i.val y.val) →
      k (x, back) ⦃ post ⦄) :
    (core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U64) a ⟨i, j⟩ >>= k) ⦃ post ⦄ := by
  refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨i, j⟩ a (by scalar_tac) hl) ?_
  rintro ⟨x, back⟩ ⟨h1, h2, h3⟩
  exact h x back (hj ▸ h1) (by simp only [Slice.length] at h2; omega) fun y => by rw [h3]; simp [Slice.setSlice!]
/-- Borrowing two halves. -/
theorem halves {β : Type} (a : Slice U64) (i : Usize) (hl : a.val.length = 2 * i.val)
    {k : (Slice U64 × Slice U64) × (Slice U64 × Slice U64 → Slice U64) → Result β} {post : β → Prop}
    (h : ∀ x y back, x.val.length = i.val → y.val.length = i.val → (∀ n < i.val, x.val[n]! = a.val[n]!) →
      (∀ n, y.val[n]! = a.val[i.val + n]!) → (∀ x' y' : Slice U64, x'.val.length = i.val → y'.val.length = i.val →
        (back (x', y')).val = x'.val ++ y'.val) → k ((x, y), back) ⦃ post ⦄) :
    (core.slice.Slice.split_at_mut a i >>= k) ⦃ post ⦄ := by
  refine spec_bind (core.slice.Slice.split_at_mut.spec a i (by simp only [Slice.length]; omega)) ?_
  rintro ⟨⟨x, y⟩, back⟩ ⟨h1, h2, h3, h4, h5⟩
  simp only [Slice.length] at h1 h2 h5
  exact h x y back h1 (by omega) (fun n hn => h3 ▸ get_take _ hn) (fun n => h4 ▸ get_drop _ _ _)
    fun x' y' a b => (h5 x' y' a (by omega)).1

/-- The body of the loops of split_block and join_block, for the step f on four words. -/
def quarters (f : Array U64 4#usize → Result (Array U64 4#usize)) (iter : core.ops.range.Range Usize) (x0 x1 x2 x3 : Slice U64) :
    Result (ControlFlow (core.ops.range.Range Usize × Slice U64 × Slice U64 × Slice U64 × Slice U64)
      (Slice U64 × Slice U64 × Slice U64 × Slice U64)) := do
  let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x0, x1, x2, x3))
  | some i =>
    let i1 ← Slice.index_usize x0 i
    let i2 ← Slice.index_usize x1 i
    let i3 ← Slice.index_usize x2 i
    let i4 ← Slice.index_usize x3 i
    let a ← f (Array.make 4#usize [ i1, i2, i3, i4 ])
    let i5 ← Array.index_usize a 0#usize
    let i6 ← Array.index_usize a 1#usize
    let i7 ← Array.index_usize a 2#usize
    let i8 ← Array.index_usize a 3#usize
    let s ← Slice.update x0 i i5
    let s1 ← Slice.update x1 i i6
    let s2 ← Slice.update x2 i i7
    let s3 ← Slice.update x3 i i8
    ok (cont (iter1, s, s1, s2, s3))
def quarterLoop (f : Array U64 4#usize → Result (Array U64 4#usize)) (iter : core.ops.range.Range Usize) (x0 x1 x2 x3 : Slice U64) :
    Result (Slice U64 × Slice U64 × Slice U64 × Slice U64) := do
  loop (fun (iter1, x01, x11, x21, x31) => quarters f iter1 x01 x11 x21 x31) (iter, x0, x1, x2, x3)
/-- split_block and join_block, for the step f. -/
def inQuarters (f : Array U64 4#usize → Result (Array U64 4#usize)) (block : Slice U64) : Result (Slice U64) := do
  let i := Slice.len block
  let quarter ← i / 4#usize
  let i1 ← 2#usize * quarter
  let ((low, high), split_at_mut_back) ← core.slice.Slice.split_at_mut block i1
  let ((x0, x1), split_at_mut_back1) ← core.slice.Slice.split_at_mut low quarter
  let i2 ← 2#usize * quarter
  let (s, index_mut_back) ←
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U64) high { «end» := i2 }
  let ((x2, x3), split_at_mut_back2) ← core.slice.Slice.split_at_mut s quarter
  let (x01, x11, x21, x31) ← quarterLoop f { start := 0#usize, «end» := quarter } x0 x1 x2 x3
  let low1 := split_at_mut_back1 (x01, x11)
  let s1 := split_at_mut_back2 (x21, x31)
  let high1 := index_mut_back s1
  ok (split_at_mut_back (low1, high1))
theorem split_block_eq (b w p) : split_block b w p = inQuarters (fun x => split x w p) b := rfl
theorem join_block_eq (b w p) : join_block b w p = inQuarters (fun x => join x w p) b := rfl

theorem inQuarters_spec {f} {block : Slice U64} {q : ℕ} (hl : block.val.length = 4 * q) (Q : ℕ → ℕ → U64 → Prop)
    (hf : ∀ i < q, ∀ x : Array U64 4#usize, (∀ j < 4, x.val[j]! = block.val[q * j + i]!) → f x ⦃ z => ∀ j < 4, Q j i z.val[j]! ⦄) :
    inQuarters f block ⦃ r => r.val.length = 4 * q ∧ ∀ j < 4, ∀ i < q, Q j i r.val[q * j + i]! ⦄ := by
  have big : 4 * q ≤ Usize.max := hl ▸ block.property
  unfold inQuarters quarterLoop
  step as ⟨u, hu⟩
  replace hu : u.val = q := by simp only [Slice.len_val, Slice.length] at hu; omega
  obtain ⟨v, ev, hv⟩ := spec_imp_exists (Usize.mul_spec (x := 2#usize) (y := u) (by scalar_tac))
  replace hv : v.val = 2 * q := by rw [hv, hu]; rfl
  simp only [ev, bind_tc_ok]
  refine halves block v (by omega) fun lo hi back l1 l2 e1 e2 b => ?_
  refine halves lo u (by omega) fun x0 x1 back1 m0 m1 f0 f1 b1 => ?_
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨v⟩ hi (by simp only [Slice.length]; omega)) ?_
  rintro ⟨s, back3⟩ ⟨s1, s2, s3⟩
  simp only [Slice.length] at s1 s2
  have es (n : ℕ) (h : n < 2 * q) : s.val[n]! = hi.val[n]! := by
    rw [s1, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, zero_add]
  refine halves s u (by omega) fun x2 x3 back2 m2 m3 f2 f3 b2 => ?_
  refine spec_bind (range_loop _ q (fun i (y : Slice U64 × Slice U64 × Slice U64 × Slice U64) => Done (Q 0) x0.val i y.1.val ∧
    Done (Q 1) x1.val i y.2.1.val ∧ Done (Q 2) x2.val i y.2.2.1.val ∧ Done (Q 3) x3.val i y.2.2.2.val)
    (fun y => Done (Q 0) x0.val q y.1.val ∧ Done (Q 1) x1.val q y.2.1.val ∧ Done (Q 2) x2.val q y.2.2.1.val ∧
      Done (Q 3) x3.val q y.2.2.2.val) _ _ hu (by simp) ⟨.start, .start, .start, .start⟩ ?_ ?_) ?_
  · rintro i it it' ⟨y0, y1, y2, y3⟩ lt e ⟨d0, d1, d2, d3⟩
    have := d0.1; have := d1.1; have := d2.1; have := d3.1
    dsimp only at *
    simp only [quarters, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [slice_at y0 i (by omega), slice_at y1 i (by omega), slice_at y2 i (by omega), slice_at y3 i (by omega)]
    simp only [bind_tc_ok]
    refine spec_bind (hf i lt _ fun j hj => ?_) fun z hz => ?_
    · rw [d0.2.2 _ le_rfl, d1.2.2 _ le_rfl, d2.2.2 _ le_rfl, d3.2.2 _ le_rfl, f0 _ (by omega), f1, f2 _ (by omega), f3,
        e1 _ (by omega), e1 _ (by omega), es _ (by omega), es _ (by omega), e2, e2, hu, hv]
      interval_cases j
      · simp
      · simp
      · simp [mul_comm]
      · simp [show 2 * q + (q + i.val) = q * 3 + i.val by ring]
    · simp only [index_at z 0#usize, index_at z 1#usize, index_at z 2#usize, index_at z 3#usize, bind_tc_ok,
        slice_put y0 i _ (by omega), slice_put y1 i _ (by omega), slice_put y2 i _ (by omega), slice_put y3 i _ (by omega)]
      exact spec.ret ⟨_, rfl, d0.set (by omega) (hz 0 (by omega)), d1.set (by omega) (hz 1 (by omega)),
        d2.set (by omega) (hz 2 (by omega)), d3.set (by omega) (hz 3 (by omega))⟩
  · rintro it ⟨y0, y1, y2, y3⟩ e d
    simp only [quarters, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, d⟩
  · rintro ⟨y0, y1, y2, y3⟩ ⟨d0, d1, d2, d3⟩
    have := d0.1; have := d1.1; have := d2.1; have := d3.1
    dsimp only at *
    have c1 := b1 y0 y1 (by omega) (by omega)
    have c2 := b2 y2 y3 (by omega) (by omega)
    have n2 : (back2 (y2, y3)).val.length = 2 * q := by rw [c2, List.length_append]; omega
    have c3 := s3 (back2 (y2, y3))
    have n1 : (back1 (y0, y1)).val.length = 2 * q := by rw [c1, List.length_append]; omega
    have n3 : (back3 (back2 (y2, y3))).val.length = 2 * q := by rw [c3]; simp; omega
    refine spec.ret ?_
    rw [b _ _ (by omega) (by omega)]
    refine ⟨by rw [List.length_append]; omega, fun j hj i lt => ?_⟩
    have g3 (n : ℕ) (h : n < 2 * q) : (back3 (back2 (y2, y3))).val[n]! = (y2.val ++ y3.val)[n]! := by
      rw [c3, List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩, c2, Nat.sub_zero]
    rw [get_append, n1]
    interval_cases j
    · rw [if_pos (by omega), c1, get_append, if_pos (by omega), mul_zero, zero_add]; exact d0.2.1 i lt
    · rw [if_pos (by omega), c1, get_append, if_neg (by omega), show q * 1 + i - y0.val.length = i by omega]; exact d1.2.1 i lt
    · rw [if_neg (by omega), g3 _ (by omega), get_append, if_pos (by omega), show q * 2 + i - 2 * q = i by omega]; exact d2.2.1 i lt
    · rw [if_neg (by omega), g3 _ (by omega), get_append, if_neg (by omega), show q * 3 + i - 2 * q - y2.val.length = i by omega]
      exact d3.2.1 i lt
end Refine.MoulinUnaided.Ring
