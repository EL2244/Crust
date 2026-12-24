import Refine.LargeEngine.Proof.Matrices.Blocks
/-! Two rows of one block in a product with a matrix. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Apply
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.text (Text)
open seed_engine (Abort)
open Calls
variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {ρ : Ring} [L : Laws B ρ]

theorem min_spec (a b : Usize) : core.cmp.Ord.min.trait_default core.cmp.OrdUsize a b ⦃ r => r.val = min a.val b.val ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, core.cmp.impls.OrdUsize.min]; split <;> scalar_tac
theorem row_low {m : base.Matrix} {M : Mat} (hm : IsMat ρ m M) {r : ℕ} (hr : r < M.rows) :
    IsRow ρ ((m.at.val.drop (r * M.cols)).take M.cols) fun c => scalar ρ m.at.val[r * M.cols + c]! := fun c hc => by
  have l : r * M.cols + c < m.at.val.length := hm.length ▸ index_lt hr (hm.row_length hr ▸ hc)
  simp only [List.getElem_take, List.getElem_drop, bang l]
  exact isScalar_self (hm.good _ (List.getElem_mem l))
theorem nats_slice (l : List U64) (a n : ℕ) {c : ℕ} (h : c < n) : (nats (l.slice a (a + n))).getD c 0 = (nats l).getD (a + c) 0 := by
  rw [nats_getD, nats_getD, List.slice, List.getElem?_take, if_pos (by omega), List.getElem?_drop]

/-- The words v[r w + a ..][.. len], to read and to write. -/
theorem read_spec {T β : Type} {v : alloc.vec.Vec T} {r w a len : Usize} (h : r.val * w.val + a.val + len.val ≤ v.val.length)
    {k : Slice T → Result β} {post : β → Prop}
    (hk : ∀ s : Slice T, s.val = (v.val.drop (r.val * w.val + a.val)).slice 0 len.val → s.length = len.val → k s ⦃ post ⦄) :
    (do
      let i ← r * w
      let j ← i + a
      let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) v { start := j }
      let t ← core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := len } s
      k t) ⦃ post ⦄ := by
  have := v.property
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨s, hs, ls⟩
  have : len.val ≤ s.length := by rw [ls, alloc.vec.Vec.length]; omega
  step as ⟨t, ht, lt⟩
  exact hk t (by rw [ht, hs, hj, hi]) lt
theorem lend_spec {T β : Type} {v : alloc.vec.Vec T} {r w a len : Usize} (h : r.val * w.val + a.val + len.val ≤ v.val.length)
    {k : Slice T → (Slice T → alloc.vec.Vec T) → (Slice T → Slice T) → Result β} {post : β → Prop}
    (hk : ∀ (s : Slice T) b b', s.length = len.val →
      (∀ y : Slice T, y.length = len.val → (b (b' y)).val = v.val.setSlice! (r.val * w.val + a.val) y.val) → k s b b' ⦃ post ⦄) :
    (do
      let i ← r * w
      let j ← i + a
      let (s, b) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice T) v { start := j }
      let (t, b') ← core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := len } s
      k t b b') ⦃ post ⦄ := by
  have := v.property
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨s, b, hs, ls, hb⟩
  have : len.val ≤ s.length := by rw [ls, alloc.vec.Vec.length]; omega
  step as ⟨t, b', ht, lt, hb'⟩
  exact hk t b b' lt fun y hy => by rw [hb, hb', hs, hj, hi, setSlice_twice _ _ (by rw [Slice.length] at hy; omega)]

include L in
/-- The rows r and r' act on the block, and the products go to the two halves of the pair. -/
theorem rows_spec {β : Type} {m : base.Matrix} {M : Mat} (hm : IsMat ρ m M) (r r' : Usize) (hr : r.val < M.rows) (hr' : r'.val < M.rows)
    (pair : Slice (UScalar ty)) (block : alloc.vec.Vec (UScalar ty)) (hp : pair.val.length = 2 * blockOf ρ) (rp : Reduced ρ pair.val)
    (hb : block.val.length = M.cols * blockOf ρ) (rb : Reduced ρ block.val) {k : alloc.vec.Vec (UScalar ty) → Result β} {post : β → Prop}
    (hk : ∀ y : alloc.vec.Vec (UScalar ty), (Became ρ pair.val y.val fun i => see ρ pair.val i + ∑ c ∈ range M.cols,
      (M.val (if i < per ρ * blockOf ρ then r.val else r'.val) c : ZMod (size ρ)) *
        see ρ block.val (c * (per ρ * blockOf ρ) + i % (per ρ * blockOf ρ))) → k y ⦃ post ⦄) :
    (do
      let s9 ← base.Matrix.row m r
      let s10 ← base.Matrix.row m r'
      let s12 ← B.add_rows pair (s9, s10) block.deref
      let b ← alloc.vec.Vec.is_empty Global m.high
      let y ← if b then Result.ok (alloc.vec.Vec.mk s12) else do
        let i9 ← r * m.cols
        let i10 ← r + 1#usize
        let i11 ← i10 * m.cols
        let s14 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U64) m.high { start := i9, «end» := i11 }
        let i12 ← r' * m.cols
        let i13 ← r' + 1#usize
        let i14 ← i13 * m.cols
        let s15 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U64) m.high { start := i12, «end» := i14 }
        let s17 ← B.add_high s12 (s14, s15) block.deref
        Result.ok (alloc.vec.Vec.mk s17)
      k y) ⦃ post ⦄ := by
  have W := Calls.wide
  have caps := hm.caps
  have small := hm.small
  have eb : block.deref.val = block.val := by simp [alloc.vec.Vec.deref]
  step with matrix_row m M hm r hr as ⟨a, ha⟩
  step with matrix_row m M hm r' hr' as ⟨a', ha'⟩
  have la : a.val.length = M.cols := ha ▸ hm.row_length hr
  have la' : a'.val.length = M.cols := ha' ▸ hm.row_length hr'
  step with Base.add_rows_spec B pair block.deref a a' _ _ (ha ▸ row_low hm hr) (ha' ▸ row_low hm hr') (by omega) hp (by rw [eb, hb, la])
    (by omega) rp (eb ▸ rb) as ⟨s, hs⟩
  rw [eb, la] at hs
  have key : ∀ i, ∀ c ∈ range M.cols, (M.val (if i < per ρ * blockOf ρ then r.val else r'.val) c : ZMod (size ρ)) =
      ((if i < per ρ * blockOf ρ then scalar ρ m.at.val[r.val * M.cols + c]! else scalar ρ m.at.val[r'.val * M.cols + c]! : ℤ) : ZMod (size ρ)) +
      (above ρ ((nats m.high.val).getD ((if i < per ρ * blockOf ρ then r.val else r'.val) * M.cols + c) 0) : ZMod (size ρ)) := fun i c hc => by
    split
    · rw [← cast_down (hm.val _ hr c (mem_range.1 hc)), Int.cast_add]
    · rw [← cast_down (hm.val _ hr' c (mem_range.1 hc)), Int.cast_add]
  step as ⟨b, hb'⟩
  refine spec_bind ?_ hk
  by_cases e : m.high.val = []
  · rw [if_pos (by simp [hb', e]), spec_ok]
    refine hs.congr fun i _ => congrArg _ (sum_congr rfl fun c hc => ?_)
    rw [key i c hc]; simp [e, nats]
  rw [if_neg (by simp [hb', e])]
  have lh := hm.high.resolve_left e
  have u := succ_mul_le (n := M.cols) hr
  have u' := succ_mul_le (n := M.cols) hr'
  have mc := hm.cols
  refine Planes.ends_spec (by rw [mc]; omega) (by omega) fun i j hi hj => ?_
  rw [mc] at hi hj
  step as ⟨t, ht, lt⟩
  refine Planes.ends_spec (by rw [mc]; omega) (by omega) fun i' j' hi' hj' => ?_
  rw [mc] at hi' hj'
  step as ⟨t', ht', lt'⟩
  replace lt : t.val.length = M.cols := by rw [Slice.length] at lt; omega
  replace lt' : t'.val.length = M.cols := by rw [Slice.length] at lt'; omega
  step with Base.add_high_spec B s block.deref t t' (by omega) (hs.length.trans hp) (by rw [eb, hb, lt]) (by omega) hs.reduced as ⟨y, hy⟩
  refine (hs.trans hy).congr fun z hz => ?_
  rw [hs.see hz, eb, lt, add_assoc, ← sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun c hc => ?_)
  rw [key z c hc, add_mul, ht, ht', hj, hj', hi, hi']
  split <;> rw [nats_slice _ _ _ (mem_range.1 hc)]

include L in
theorem turn_spec {m : base.Matrix} {M : Mat} (hm : IsMat ρ m M) (w size first len : Usize) (block : alloc.vec.Vec (UScalar ty))
    {X U : ℕ → ℕ → ZMod (LargeEngine.size ρ)} (hs : size.val = blockOf ρ) (hw : w.val < 2 ^ 44) (hl : len.val ≤ size.val)
    (hf : first.val + len.val ≤ w.val) (hb : block.val.length = M.cols * blockOf ρ) (rb : Reduced ρ block.val)
    (hX : ∀ c < M.cols, ∀ i < per ρ * len.val, see ρ block.val (c * (per ρ * blockOf ρ) + i) = X c (per ρ * first.val + i))
    (h : Usize) (hh : 2 * h.val < M.rows) (it it' : Span) (e : nextOf it = .ok (some h, it')) (v pair : alloc.vec.Vec (UScalar ty))
    (hv : Mid ρ M.rows w.val (fun r j => U r j + ∑ c ∈ range M.cols, M.val r c * X c j) U
      (fun r j => j < per ρ * first.val ∨ r < 2 * h.val ∧ j < per ρ * (first.val + len.val)) v.val)
    (hp : pair.val.length = 2 * blockOf ρ) (rp : Reduced ρ pair.val) :
    base.Matrix.apply_loop0_loop0.body B m.rows m.cols m.at m.high w size block first len it v pair ⦃ r => ∃ v' pair',
      r = .cont (it', v', pair') ∧ Mid ρ M.rows w.val (fun r j => U r j + ∑ c ∈ range M.cols, M.val r c * X c j) U
        (fun r j => j < per ρ * first.val ∨ r < 2 * (h.val + 1) ∧ j < per ρ * (first.val + len.val)) v'.val ∧
      pair'.val.length = 2 * blockOf ρ ∧ Reduced ρ pair'.val ⦄ := by
  have W := Calls.wide
  have caps := hm.caps
  have mr := hm.rows
  have := block_le ρ
  have lv := hv.length
  have big : M.rows * w.val ≤ 2 ^ 16 * 2 ^ 44 := Nat.mul_le_mul caps.1.le hw.le
  simp only [base.Matrix.apply_loop0_loop0.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
  step as ⟨r, hr⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step with min_spec i2 i3 as ⟨r', hr'⟩
  have br : r.val < M.rows := by omega
  have br' : r'.val < M.rows := by omega
  have u := succ_mul_le (n := w.val) br
  have u' := succ_mul_le (n := w.val) br'
  step as ⟨s, back, es, ls, hback⟩
  refine read_spec (by omega) fun s2 e2 l2 => ?_
  have : s.length = s2.length := by omega
  step as ⟨s3, e3⟩
  step as ⟨i6, h6⟩
  have lp : (back s3).val.length = 2 * blockOf ρ := by rw [hback, List.length_setSlice!, hp]
  step as ⟨s4, back1, e4, l4, hback1⟩
  refine read_spec (by omega) fun s6 e6 l6 => ?_
  have : s4.length = s6.length := by omega
  step as ⟨s7, e7⟩
  have ep : (back1 s7).slice.val = (pair.val.setSlice! 0 s2.val).setSlice! size.val s6.val := by
    rw [hback1, e7, alloc.vec.Vec.setSlice!, Slice.setSlice!_val, ← e3, ← hback]; rfl
  have r2 : Reduced ρ s2.val := e2 ▸ (hv.reduced.drop _).slice _ _
  have r6 : Reduced ρ s6.val := e6 ▸ (hv.reduced.drop _).slice _ _
  rw [Slice.length] at l2 l6
  refine rows_spec B hm r r' br br' _ block (by simp [ep, hp]) (ep ▸ (rp.setSlice r2 _).setSlice r6 _) hb rb fun y hy => ?_
  have ly : y.val.length = 2 * blockOf ρ := by simp [hy.length, ep, hp]
  have pl : per ρ * len.val ≤ per ρ * blockOf ρ := Nat.mul_le_mul_left _ (by omega)
  have pf : per ρ * first.val + per ρ * len.val ≤ per ρ * w.val := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hf
  have two : per ρ * (back1 s7).slice.val.length = per ρ * blockOf ρ + per ρ * blockOf ρ := by simp [ep, hp]; ring
  have low : ∀ i < per ρ * len.val, see ρ y.val i = U r.val (per ρ * first.val + i) +
      ∑ c ∈ range M.cols, M.val r.val c * X c (per ρ * first.val + i) := fun i hi => by
    rw [hy.see (by omega), ep, see_setSlice _ _ (by simp; omega), if_neg (by rw [hs]; omega), see_setSlice _ _ (by omega),
      if_pos (by rw [l2]; simpa), Nat.mul_zero, Nat.sub_zero, e2, see_read _ _ _ _ _ hi, hv.old _ br _ (by omega) (by omega),
      if_pos (by omega), Nat.mod_eq_of_lt (by omega)]
    exact congrArg _ (sum_congr rfl fun c hc => by rw [hX c (mem_range.1 hc) i hi])
  have high : ∀ i < per ρ * len.val, see ρ y.val (per ρ * size.val + i) = U r'.val (per ρ * first.val + i) +
      ∑ c ∈ range M.cols, M.val r'.val c * X c (per ρ * first.val + i) := fun i hi => by
    rw [hy.see (by rw [hs]; omega), ep, see_setSlice _ _ (by simp; omega), if_pos (by rw [l6, Nat.mul_add]; omega), Nat.add_sub_cancel_left,
      e6, see_read _ _ _ _ _ hi, hv.old _ br' _ (by omega) (by omega), hs, if_neg (by omega), Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    exact congrArg _ (sum_congr rfl fun c hc => by rw [hX c (mem_range.1 hc) i hi])
  refine lend_spec (by omega) fun s14 b2 b3 l14 put => ?_
  step as ⟨s15, e15, l15⟩
  have : s14.length = s15.length := by omega
  step as ⟨s16, e16⟩
  have m1 := hv.put (s := s15.val) (a := first.val) br (by rw [← Slice.length]; omega) (e15 ▸ hy.reduced.slice _ _) fun i hi => by
    rw [← Slice.length, l15] at hi
    rw [e15, see_slice, if_pos (by simpa), Nat.mul_zero, Nat.zero_add, low i hi]
  rw [← put s15 l15, ← e16] at m1
  refine lend_spec (by rw [m1.length]; omega) fun s19 b4 b5 l19 put' => ?_
  step as ⟨i13, h13⟩
  step as ⟨s20, e20, l20⟩
  replace l20 : s20.length = len.val := by omega
  have : s19.length = s20.length := by omega
  step as ⟨s21, e21⟩
  have m2 := m1.put (s := s20.val) (a := first.val) br' (by rw [← Slice.length]; omega) (e20 ▸ hy.reduced.slice _ _) fun i hi => by
    rw [← Slice.length, l20] at hi
    rw [e20, see_slice, if_pos (by rw [h13, Nat.add_sub_cancel_left]; exact hi), high i hi]
  rw [← put' s20 l20, ← e21] at m2
  refine ⟨_, _, rfl, m2.congr fun a ha j _ => ?_, ly, hy.reduced⟩
  rw [e16, e21, ← Slice.length, ← Slice.length, l15, l20]
  omega

end Refine.LargeEngine.Proof.Apply
