import Refine.SeedEngine.Proof.Tree.Base
/-! # Products of pairs, bound bits and the layers above the leaves -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Finset

theorem elK_zipWith {f : K → K → K} {r a b : List k.K} (h : elsK r = List.zipWith f (elsK a) (elsK b)) (hl : a.length = b.length) :
    r.length = a.length ∧ ∀ n < a.length, elK r[n]! = f (elK a[n]!) (elK b[n]!) := by
  have l : r.length = a.length := by simpa [hl] using congrArg List.length h
  refine ⟨l, fun n hn => ?_⟩
  rw [← elsK_get (l ▸ hn), ← elsK_get hn, ← elsK_get (hl ▸ hn), h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, elsK, hn, hl ▸ hn]
theorem pairs_spec (N : Usize) (out v : Slice k.K) (h : out.val.length ≤ N.val) (hv : 2 * out.val.length ≤ v.val.length) :
    link.tree.pairs N out v ⦃ r => r.val.length = out.val.length ∧
      ∀ n < out.val.length, elK r.val[n]! = up (fun j => elK v.val[j]!) n ⦄ := by
  have big : v.val.length ≤ Usize.max := v.property
  unfold link.tree.pairs link.tree.pairs_loop
  refine spec_bind (index_loop _ (fun i (x : Array k.K N × Array k.K N) =>
    ∀ j < i, x.1.val[j]! = v.val[2 * j]! ∧ x.2.val[j]! = v.val[2 * j + 1]!)
    (fun (x : Array k.K N × Array k.K N) => ∀ j < out.val.length, x.1.val[j]! = v.val[2 * j]! ∧ x.2.val[j]! = v.val[2 * j + 1]!)
    _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨a, b⟩ hi en I
    have hi : i.val < out.val.length := by simpa using hi
    have la : a.val.length = N.val := a.property
    have lb : b.val.length = N.val := b.property
    simp only [link.tree.pairs_loop.body, en, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨k1, ek1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨k2, ek2⟩
    step as ⟨a1, ea⟩
    step as ⟨b1, eb⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    have k1' : k1 = v.val[2 * i.val]! := by rw [ek1, getElem!_pos v.val _ (by omega)]; simp only [e1]
    have k2' : k2 = v.val[2 * i.val + 1]! := by rw [ek2, getElem!_pos v.val _ (by omega)]; simp only [e3, e2]
    dsimp only at I ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
    · rw [← (I j c).1, ← (I j c).2, ea, eb]; constructor <;> simp_lists
    · rw [← k1', ← k2', ea, eb]; constructor <;> simp_lists
  · rintro it it' ⟨a, b⟩ en I
    simp only [link.tree.pairs_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩
  · rintro ⟨a, b⟩ I
    have la : a.val.length = N.val := a.property
    have lb : b.val.length = N.val := b.property
    dsimp only at I ⊢
    step as ⟨s, es, ls⟩
    step as ⟨s1, es1, ls1⟩
    have ls : s.val.length = out.val.length := by simpa using ls
    have ls1 : s1.val.length = out.val.length := by simpa using ls1
    refine spec_mono (times_into_spec out s s1 (by omega) (by omega)) fun r hr => ?_
    obtain ⟨l, e⟩ := elK_zipWith hr (by omega)
    refine ⟨by omega, fun n hn => ?_⟩
    rw [e n (by omega), up, ← (I n hn).1, ← (I n hn).2, es, es1]
    congr 2 <;> simp_lists
theorem roomLayer_spec (len : Usize) (h : len.val + 4 ≤ Usize.max) : link.tree.Layer.room len ⦃ L => L.len = len ∧
    L.v.val.length = len.val + 4 ∧ ∀ n < len.val + 4, elK L.v.val[n]! = 1 ⦄ := by
  unfold link.tree.Layer.room
  step as ⟨i, ei⟩
  step with alloc.vec.from_elem_spec k.K.Insts.CoreCloneClone k.K.ONE i (cloneK _) as ⟨v, ev, lv⟩
  refine ⟨by simp [ev, ei], fun n hn => ?_⟩
  rw [ev, getElem!_pos _ _ (by simp; omega)]; simp
theorem bind_spec (N : Usize) (out v : Slice k.K) (s : k.K) (count : ℕ) (h : out.val.length = 2 * count) (hN : 2 * count ≤ N.val)
    (hv : 4 * count ≤ v.val.length) : link.tree.bind N out v s ⦃ r => r.val.length = out.val.length ∧
      ∀ n < 2 * count, elK r.val[n]! = bindAt (elK s) (fun j => elK v.val[j]!) n ⦄ := by
  have big : v.val.length ≤ Usize.max := v.property
  unfold link.tree.bind link.tree.bind_loop
  step as ⟨half, eh⟩
  have eh : half.val = count := by simp only [Slice.len_val, Slice.length] at eh; omega
  refine spec_bind (index_loop _ (fun i (x : Slice k.K × Array k.K N) => x.1.val.length = 2 * count ∧
    ∀ n < 2 * i, x.1.val[n]! = v.val[4 * (n / 2) + n % 2]! ∧
      elK x.2.val[n]! = elK v.val[4 * (n / 2) + n % 2]! + elK v.val[4 * (n / 2) + 2 + n % 2]!)
    (fun (x : Slice k.K × Array k.K N) => x.1.val.length = 2 * count ∧ ∀ n < 2 * count, x.1.val[n]! = v.val[4 * (n / 2) + n % 2]! ∧
      elK x.2.val[n]! = elK v.val[4 * (n / 2) + n % 2]! + elK v.val[4 * (n / 2) + 2 + n % 2]!)
    _ _ _ (by simp) ⟨h, by simp⟩ ?_ ?_) ?_
  · rintro i it it' ⟨a, b⟩ hi en ⟨la, I⟩
    have lb : b.val.length = N.val := b.property
    dsimp only at la I
    have get : ∀ (x : k.K) (j : Usize) (hj : j.val < v.val.length) (m : ℕ), x = v.val[j.val] → j.val = m → x = v.val[m]! :=
      fun x j hj m e e' => by rw [e, ← e', getElem!_pos v.val _ hj]
    simp only [link.tree.bind_loop.body, en, bind_tc_ok]
    step as ⟨i0, e0⟩
    step as ⟨k1, ek1⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨k2, ek2⟩
    step as ⟨i3, e3⟩
    step as ⟨o1, eo1⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨o2, eo2⟩
    step as ⟨i6, e6⟩
    step as ⟨k3, ek3⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨k4, ek4⟩
    step as ⟨k5, ek5⟩
    step as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    step as ⟨k6, ek6⟩
    step as ⟨i11, e11⟩
    step as ⟨i12, e12⟩
    step as ⟨k7, ek7⟩
    step as ⟨k8, ek8⟩
    step as ⟨i13, e13⟩
    step as ⟨d1, ed1⟩
    step as ⟨i14, e14⟩
    step as ⟨i15, e15⟩
    step as ⟨d2, ed2⟩
    have g1 := get k1 i0 (by omega) (4 * i.val) ek1 (by omega)
    have g2 := get k2 i2 (by omega) (4 * i.val + 1) ek2 (by omega)
    have g3 := get k3 i6 (by omega) (4 * i.val) ek3 (by omega)
    have g4 := get k4 i8 (by omega) (4 * i.val + 2) ek4 (by omega)
    have g6 := get k6 i10 (by omega) (4 * i.val + 1) ek6 (by omega)
    have g7 := get k7 i12 (by omega) (4 * i.val + 2 + 1) ek7 (by omega)
    refine ⟨_, rfl, by simp [eo2, eo1, la], fun n hn => ?_⟩
    dsimp only
    rcases (by omega : n < 2 * i.val ∨ n = 2 * i.val ∨ n = 2 * i.val + 1) with c | c | c
    · rw [← (I n c).2, ← (I n c).1, eo2, eo1, ed2, ed1]; constructor <;> simp_lists
    · rw [show n / 2 = i.val by omega, show n % 2 = 0 by omega, Nat.add_zero, Nat.add_zero, ← g4, ← g3, ← ek5, g3, ← g1,
        eo2, eo1, ed2, ed1]
      constructor <;> simp_lists
    · rw [show n / 2 = i.val by omega, show n % 2 = 1 by omega, ← g7, ← g6, ← ek8, g6, ← g2, eo2, eo1, ed2, ed1]
      constructor <;> simp_lists
  · rintro it it' ⟨a, b⟩ en I
    simp only [link.tree.bind_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, eh ▸ I⟩
  · rintro ⟨a, b⟩ ⟨la, I⟩
    have lb : b.val.length = N.val := b.property
    dsimp only at la I ⊢
    step as ⟨s1, es1, ls1⟩
    have ls1 : s1.val.length = a.val.length := by simpa using ls1
    refine spec_mono (scale_add_spec a s1 s (by omega)) fun r hr => ?_
    obtain ⟨l, e⟩ := elK_zipWith hr (by omega)
    refine ⟨by omega, fun n hn => ?_⟩
    rw [e n (by omega), bindAt, ← (I n hn).2, ← (I n hn).1, es1]
    congr 3; simp_lists
/-- A range of a vector, read. -/
theorem read_range (v : alloc.vec.Vec k.K) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice k.K) v ⟨a, b⟩ ⦃ s =>
      s.val.length = b.val - a.val ∧ ∀ j < b.val - a.val, s.val[j]! = v.val[a.val + j]! ⦄ := by
  unfold alloc.vec.Vec.index
  refine spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨a, b⟩ v.slice hab hb) ?_
  rintro s ⟨e, l⟩
  refine ⟨l, fun j hj => ?_⟩
  have e : s.val = v.val.slice a.val b.val := e
  rw [e]; simp_lists
/-- A range of a vector, written. -/
theorem write_range (v : alloc.vec.Vec k.K) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice k.K) v ⟨a, b⟩ ⦃ s back =>
      s.val.length = b.val - a.val ∧ (∀ j < b.val - a.val, s.val[j]! = v.val[a.val + j]!) ∧
      ∀ s' : Slice k.K, s'.val.length = b.val - a.val → (back s').val.length = v.val.length ∧
        ∀ j, (back s').val[j]! = if a.val ≤ j ∧ j < b.val then s'.val[j - a.val]! else v.val[j]! ⦄ := by
  unfold alloc.vec.Vec.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, b⟩ v.slice hab hb) ?_
  rintro ⟨s, back⟩ ⟨e, l, eb⟩
  have e : s.val = v.val.slice a.val b.val := e
  refine (spec_ok _).2 ⟨l, fun j hj => by rw [e]; simp_lists, fun s' ls => ?_⟩
  have : (⟨back s'⟩ : alloc.vec.Vec k.K).val = v.val.setSlice! a.val s'.val := by rw [vec_mk_val, eb]; simp; rfl
  dsimp only
  rw [this]
  refine ⟨by simp, fun j => ?_⟩
  split <;> simp_lists
namespace Above
theorem up_to_spec (m n : Usize) : link.tree.up_to m n ⦃ r => r.val = min m.val n.val ⦄ := by
  unfold link.tree.up_to
  split <;> simp only [spec_ok] <;> scalar_tac
theorem vec_set {T : Type} (v : alloc.vec.Vec T) (i : ℕ) (l : List T) : (v.setSlice! i l).val = v.val.setSlice! i l := by
  simp [alloc.vec.Vec.setSlice!, alloc.vec.Vec.val]
end Above
theorem above_spec {L f} (h : IsLayer L f) :
    link.tree.Layer.above L ⦃ L' => IsLayer L' (up f) ∧ L'.len.val = (L.len.val + 1) / 2 ⦄ := by
  have hm : L.v.val.length ≤ Usize.max := L.v.property
  have hR : link.tree.RUN.val = 64 := by simp [link.tree.RUN]
  have room := h.room
  have ones : ∀ n, (L.len.val + 1) / 2 ≤ n → up f n = 1 := fun n hn => by
    rw [up, h.ones _ (by omega), h.ones _ (by omega), mul_one]
  unfold link.tree.Layer.above
  step as ⟨i, hi⟩
  have hi : i.val = (L.len.val + 1) / 2 := hi
  step with roomLayer_spec i (by omega) as ⟨out, ho, hv, h1⟩
  step as ⟨i1, hi1⟩
  have hi1 : i1.val = (i.val + 63) / 64 := by rw [hi1, ho, hR]; rfl
  rw [ho]
  refine spec_bind (Pₘ := fun x => x.val.length = i.val + 4 ∧ ∀ n < i.val + 4, elK x.val[n]! = up f n) ?_ ?_
  · unfold link.tree.Layer.above_loop
    refine index_loop (σ := alloc.vec.Vec k.K) _ (fun r x => x.val.length = i.val + 4 ∧ (∀ n < min (64 * r) i.val, elK x.val[n]! = up f n) ∧
      ∀ n, i.val ≤ n → n < i.val + 4 → elK x.val[n]! = 1) _ _ _ _ (by simp) ?_ ?_ ?_
    · exact ⟨hv, fun n hn => by simp at hn, fun n _ hn => h1 n hn⟩
    · rintro r it it' v hr e ⟨h1, h2, h3⟩
      simp only [link.tree.Layer.above_loop.body, e, bind_tc_ok]
      step as ⟨first, hf⟩
      step as ⟨j1, hj1⟩
      step as ⟨j2, hj2⟩
      step with Above.up_to_spec as ⟨count, hc⟩
      rw [hR] at hf hj1 hc
      step as ⟨j3, hj3⟩
      step as ⟨s, back, hs, hs', hback⟩
      step as ⟨j4, hj4⟩
      step as ⟨j5, hj5⟩
      step as ⟨j6, hj6⟩
      step as ⟨s1, hs1, hs1'⟩
      have l0 : s.val.length = count.val := by have : s.val.length = j3.val - first.val := hs'; omega
      have l1 : s1.val.length = 2 * count.val := by have : s1.val.length = j6.val - j4.val := hs1'; omega
      step with pairs_spec 64#usize s s1 (by show _ ≤ 64; omega) (by omega) as ⟨s2, hs2, hs2'⟩
      rw [hback]
      refine ⟨_, rfl, by rw [Above.vec_set, List.length_setSlice!, h1], fun n hn => ?_, fun n hn hn' => ?_⟩
      · rw [Above.vec_set]
        by_cases c : n < first.val
        · rw [List.getElem!_setSlice!_prefix _ _ _ _ c]
          exact h2 n (by omega)
        · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩, hs2' _ (by omega), up, up, hs1,
            List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩,
            h.holds _ (by omega), h.holds _ (by omega)]
          congr 2 <;> omega
      · rw [Above.vec_set, List.getElem!_setSlice!_suffix _ _ _ _ (by omega)]
        exact h3 n hn hn'
    · rintro it it' v e ⟨h1, h2, h3⟩
      simp only [link.tree.Layer.above_loop.body, e, bind_tc_ok, spec_ok]
      refine ⟨_, rfl, h1, fun n hn => ?_⟩
      by_cases c : n < i.val
      · exact h2 n (by omega)
      · rw [h3 n (by omega) hn, ones n (by omega)]
  rintro v ⟨h1, h2⟩
  simp only [spec_ok]
  exact ⟨⟨h1.ge, h2, fun n hn => ones n (hi ▸ hn)⟩, hi⟩
theorem fill_of {n : ℕ} {T : ℕ → K} {w : ℕ} {row : List k.K} (hw : w < n) (h : ∀ j < 64, elK row[j]! = T (64 * w + j)) {j : ℕ}
    (hj : j < 64) : elK row[j]! = fill n T (64 * w + j) := by rw [fill, if_pos (by omega), h j hj]
theorem fill_one {n : ℕ} (T : ℕ → K) {j : ℕ} (h : 64 * n ≤ j) : fill n T j = 1 := if_neg (by omega)
variable {L A B : Type} {inst : link.tree.Leaves L A B} {l : L} {a : A} {b : B} {n : ℕ} {T : ℕ → K}
/-- The two layers above the leaves. -/
theorem pour_build (h : Pours inst l a b n T) (x y : link.tree.Layer)
    (hx : x.len.val = 32 * n ∧ x.v.val.length = 32 * n + 4 ∧ ∀ j < 32 * n + 4, elK x.v.val[j]! = 1)
    (hy : y.len.val = 16 * n ∧ y.v.val.length = 16 * n + 4 ∧ ∀ j < 16 * n + 4, elK y.v.val[j]! = 1) :
    inst.pour link.tree.Build.Insts.Seed_engineLinkTreeSink l a b (x, y) ⦃ r =>
      IsLayer r.1 (up (fill n T)) ∧ r.1.len.val = 32 * n ∧ r.1.v.val.length = 32 * n + 4 ∧
      IsLayer r.2 (up (up (fill n T))) ∧ r.2.len.val = 16 * n ⦄ := by
  have o1 : ∀ j, 32 * n ≤ j → up (fill n T) j = 1 := fun j hj => by rw [up, fill_one T (by omega), fill_one T (by omega), one_mul]
  have o2 : ∀ j, 16 * n ≤ j → up (up (fill n T)) j = 1 := fun j hj => by rw [up, o1 _ (by omega), o1 _ (by omega), one_mul]
  refine spec_mono (h.2 link.tree.Build _ (fun done s => s.1.len.val = 32 * n ∧ s.1.v.val.length = 32 * n + 4 ∧ s.2.len.val = 16 * n ∧
    s.2.v.val.length = 16 * n + 4 ∧ (∀ j < 32 * n + 4, j / 32 ∈ done ∨ 32 * n ≤ j → elK s.1.v.val[j]! = up (fill n T) j) ∧
    ∀ j < 16 * n + 4, j / 16 ∈ done ∨ 16 * n ≤ j → elK s.2.v.val[j]! = up (up (fill n T)) j) (x, y)
    ⟨hx.1, hx.2.1, hy.1, hy.2.1, fun j hj c => ?_, fun j hj c => ?_⟩ ?_) ?_
  · rw [o1 j (by simpa using c)]; exact hx.2.2 j hj
  · rw [o2 j (by simpa using c)]; exact hy.2.2 j hj
  · rintro done ⟨p, q⟩ w row hw - hr ⟨l1, l2, l3, l4, I1, I2⟩
    dsimp only at l1 l2 l3 l4 I1 I2
    have big : p.v.val.length ≤ Usize.max := p.v.property
    have lr : row.val.length = 64 := row.property
    simp only [link.tree.Build.Insts.Seed_engineLinkTreeSink.word]
    step as ⟨i, e⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step with write_range p.v i i2 (by omega) (by omega) as ⟨s, back, ls, es, eb⟩
    simp only [lift, bind_tc_ok]
    step with pairs_spec 32#usize s row.to_slice (by simp; omega) (by simp; omega) as ⟨s2, ls2, es2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step with write_range q.v i3 i5 (by omega) (by omega) as ⟨s3, back1, ls3, es3, eb1⟩
    obtain ⟨lv, ev⟩ := eb s2 (by omega)
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step with read_range (back s2) i6 i8 (by omega) (by omega) as ⟨s4, ls4, es4⟩
    step with pairs_spec 16#usize s3 s4 (by simp; omega) (by omega) as ⟨s5, ls5, es5⟩
    obtain ⟨lv1, ev1⟩ := eb1 s5 (by omega)
    have new : ∀ j, j / 32 = w.val → elK (back s2).val[j]! = up (fill n T) j := fun j c => by
      rw [ev, if_pos (by omega), es2 _ (by omega), up, up, to_slice_val, fill_of hw hr (by omega), fill_of hw hr (by omega)]
      congr 2 <;> omega
    refine ⟨l1, lv.trans l2, l3, lv1.trans l4, fun j hj c => ?_, fun j hj c => ?_⟩
    · by_cases d : j / 32 = w.val
      · exact new j d
      · dsimp only
        rw [ev, if_neg (by omega)]
        exact I1 j hj (by simpa [d] using c)
    · dsimp only
      by_cases d : j / 16 = w.val
      · rw [ev1, if_pos (by omega), es5 _ (by omega), up, up, es4 _ (by omega), es4 _ (by omega), new _ (by omega), new _ (by omega)]
        congr 2 <;> omega
      · rw [ev1, if_neg (by omega)]
        exact I2 j hj (by simpa [d] using c)
  · rintro ⟨p, q⟩ ⟨l1, l2, l3, l4, I1, I2⟩
    dsimp only at l1 l2 l3 l4 I1 I2 ⊢
    exact ⟨⟨by omega, fun j hj => I1 j (by omega) (by rw [mem_range]; omega), fun j hj => o1 j (by omega)⟩, l1, l2,
      ⟨by omega, fun j hj => I2 j (by omega) (by rw [mem_range]; omega), fun j hj => o2 j (by omega)⟩, l3⟩
/-- The leaves after the first round on them. -/
theorem pour_bound (h : Pours inst l a b n T) (x : link.tree.Layer) (z : k.K) (hx : x.len.val = 32 * n)
    (hv : x.v.val.length = 32 * n + 4) (ho : ∀ j, 32 * n ≤ j → j < 32 * n + 4 → elK x.v.val[j]! = 1) :
    inst.pour link.tree.Bound.Insts.Seed_engineLinkTreeSink l a b (x, z) ⦃ r =>
      IsLayer r.1 (bindAt (elK z) (fill n T)) ∧ r.1.len.val = 32 * n ⦄ := by
  have o1 : ∀ j, 32 * n ≤ j → bindAt (elK z) (fill n T) j = 1 := fun j hj => by
    rw [bindAt, fill_one T (by omega), fill_one T (by omega), CharTwo.add_self_eq_zero, mul_zero, add_zero]
  refine spec_mono (h.2 link.tree.Bound _ (fun done s => s.1.len.val = 32 * n ∧ s.1.v.val.length = 32 * n + 4 ∧ s.2 = z ∧
    ∀ j < 32 * n + 4, j / 32 ∈ done ∨ 32 * n ≤ j → elK s.1.v.val[j]! = bindAt (elK z) (fill n T) j) (x, z)
    ⟨hx, hv, rfl, fun j hj c => ?_⟩ ?_) ?_
  · have c : 32 * n ≤ j := by simpa using c
    rw [o1 j c]; exact ho j c hj
  · rintro done ⟨p, q⟩ w row hw - hr ⟨l1, l2, l3, I⟩
    dsimp only at l1 l2 l3 I
    subst l3
    have big : p.v.val.length ≤ Usize.max := p.v.property
    have lr : row.val.length = 64 := row.property
    simp only [link.tree.Bound.Insts.Seed_engineLinkTreeSink.word]
    step as ⟨i, e⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step with write_range p.v i i2 (by omega) (by omega) as ⟨s, back, ls, es, eb⟩
    simp only [lift, bind_tc_ok]
    step with bind_spec 32#usize s row.to_slice q 16 (by omega) (by simp) (by simp) as ⟨s2, ls2, es2⟩
    obtain ⟨lv, ev⟩ := eb s2 (by omega)
    refine ⟨l1, lv.trans l2, rfl, fun j hj c => ?_⟩
    dsimp only
    by_cases d : j / 32 = w.val
    · rw [ev, if_pos (by omega), es2 _ (by omega), bindAt, bindAt, to_slice_val, fill_of hw hr (by omega), fill_of hw hr (by omega),
        show 64 * w.val + (4 * ((j - i.val) / 2) + (j - i.val) % 2) = 4 * (j / 2) + j % 2 by omega,
        show 64 * w.val + (4 * ((j - i.val) / 2) + 2 + (j - i.val) % 2) = 4 * (j / 2) + 2 + j % 2 by omega]
    · rw [ev, if_neg (by omega)]
      exact I j hj (by simpa [d] using c)
  · rintro ⟨p, q⟩ ⟨l1, l2, -, I⟩
    dsimp only at l1 l2 I ⊢
    exact ⟨⟨by omega, fun j hj => I j (by omega) (by rw [mem_range]; omega), fun j hj => o1 j (by omega)⟩, l1⟩

end Refine.SeedEngine.Proof
