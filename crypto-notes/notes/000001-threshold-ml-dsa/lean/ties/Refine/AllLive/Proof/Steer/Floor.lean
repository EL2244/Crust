import Refine.AllLive.Proof.Steer.Score
/-! # steer.rs: two lower bounds on the score of an offset -/
namespace AllLive.Tie.Steer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Common Rust all_live AllLive.Tie.SteerModel
open Rime (Phase phase turn co phases cells nearest times conj least shiftOf)
open Refine.Mldsa (Poly SignedPoly Red rq ri si centre1 norm1 intProduct AllUnder AllRed vq vi IsMatrix)

theorem lift_row_spec (base : Array U8 256#usize) (cut : U8) :
    all_live.steer.lift_row base cut ⦃ r => ∀ i < 256, (r.val[i]!).val = ((base.val[i]!).val + cut.val) % 256 ⦄ := by
  unfold all_live.steer.lift_row all_live.steer.lift_row_loop
  refine spec_mono (fill_loop _ (fun i (x : U8) => x.val = ((base.val[i]!).val + cut.val) % 256)
    _ _ _ (by simp) (by simp) ?_ ?_) fun r hr k hk => hr.1 k (Nat.zero_le _) hk
  · intro i it it' o _ hi e _ _
    unfold all_live.steer.lift_row_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (array_index base i hi) fun x hx => ?_
    simp only [Std.lift, bind_tc_ok]
    exact spec_bind (Array.update_spec o i _ (by simpa using hi)) fun o' ho => (spec_ok _).2 ⟨core.num.U8.wrapping_add x cut, by rw [add8, hx], by rw [ho]⟩
  · intro it it' o e
    unfold all_live.steer.lift_row_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok]; exact (spec_ok _).2 rfl
theorem lift_spec (base : Slice (Array U8 256#usize)) (cut : U8) : all_live.steer.lift base cut ⦃ r => r.val.length = base.val.length ∧
    ∀ l < base.val.length, ∀ i < 256, (at2 r.val l i).val = ((at2 base.val l i).val + cut.val) % 256 ⦄ := by
  have hn : (Slice.len base).val = base.val.length := by simp
  unfold all_live.steer.lift all_live.steer.lift_loop
  refine spec_bind (rows_spec _ (fun _ => rfl) _ _) fun o ho => ?_
  refine spec_mono (fill_list (fun x : alloc.vec.Vec (Array U8 256#usize) => x.val) _ (fun l x => ∀ i < 256,
      (x.val[i]!).val = ((at2 base.val l i).val + cut.val) % 256) _ _ _
    (Nat.zero_le _) (by omega) ?_ ?_) fun r hr => ⟨by have := hr.1; omega, fun p hp => hr.2.1 p (Nat.zero_le _) (by omega)⟩
  · intro l it it' s _ hl e hs _ _
    unfold all_live.steer.lift_loop.body; unfold nextOf at e
    dsimp only at hs ⊢; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (slice_index base l (by omega)) fun x hx => spec_bind (lift_row_spec x cut) fun z hz => ?_
    refine spec_bind (vec_put s l (by omega)) ?_
    rintro ⟨_, back⟩ ⟨-, hb⟩
    exact (spec_ok _).2 ⟨_, z, by rw [hx] at hz; exact hz, hb z, rfl⟩
  · intro it it' s e
    unfold all_live.steer.lift_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok]; exact (spec_ok _).2 rfl
theorem tent_spec (u top : U8) : all_live.steer.tent u top ⦃ r => r.val = tent top.val u.val ⦄ := by
  unfold all_live.steer.tent
  simp only [Std.lift, bind_tc_ok]
  split <;> rename_i c <;> simp only [spec_ok, sat_sub8, tent] <;> simp only [UScalar.lt_equiv, sat_sub8] at c <;> omega
/-- The sum of the bytes of an array. -/
def sumOf {N : Usize} (a : Array U8 N) : ℕ := ∑ i ∈ range N.val, (a.val[i]!).val
theorem sumOf_le {N : Usize} (a : Array U8 N) : sumOf a ≤ N.val * 255 :=
  (sum_le_card_nsmul _ _ 255 fun i _ => by scalar_tac).trans (by simp)
theorem sumOf_zero (N : Usize) : sumOf (Array.repeat N 0#u8) = 0 :=
  sum_eq_zero fun i hi => by rw [repeat_get _ _ (mem_range.1 hi)]; rfl
theorem sumOf_add {N : Usize} {a b : Array U8 N} {f : ℕ → ℕ} (h : ∀ i < N.val, (b.val[i]!).val ≤ (a.val[i]!).val + f i) :
    sumOf b ≤ sumOf a + ∑ i ∈ range N.val, f i := by
  rw [sumOf, sumOf, ← sum_add_distrib]; exact sum_le_sum fun i hi => h i (mem_range.1 hi)
theorem total_spec {N : Usize} (a : Array U8 N) : all_live.steer.total a ⦃ r => r.val ≤ sumOf a ⦄ := by
  unfold all_live.steer.total all_live.steer.total_loop
  refine range_loop _ N.val (fun i (s : U32) => s.val ≤ ∑ k ∈ range i, (a.val[k]!).val) _ _ _ rfl (by simp) (by simp) ?_ ?_
  · intro i it it' s hi e h
    unfold all_live.steer.total_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (array_index a i hi) fun x hx => ?_
    refine spec_bind (UScalar.cast_inBounds_spec .U32 x (by scalar_tac)) fun y hy => ?_
    simp only [Std.lift, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [core.num.U32.wrapping_add_val_eq, sum_range_succ, ← hx, hy]
    exact (Nat.mod_le _ _).trans (by omega)
  · intro it s e h
    unfold all_live.steer.total_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- The tent at place i of a row and a turned column. -/
def tentAt (top : ℕ) (a turned : List U8) (i : ℕ) : ℕ := tent top (((a[i]!).val + (turned[i]!).val) % 256)
theorem add_tents_spec (a b turned : Slice U8) (ha : a.val.length = 32) (hb : b.val.length = 32) (ht : turned.val.length = 32)
    (top : U8) (sa sb : Array U8 32#usize) : all_live.steer.add_tents a b turned top sa sb ⦃ ra rb =>
      sumOf ra ≤ sumOf sa + ∑ i ∈ range 32, tentAt top.val a.val turned.val i ∧
      sumOf rb ≤ sumOf sb + ∑ i ∈ range 32, tentAt top.val b.val turned.val i ⦄ := by
  unfold all_live.steer.add_tents all_live.steer.add_tents_loop
  refine range_loop _ 32 (fun n (x : Array U8 32#usize × Array U8 32#usize) =>
    (∀ j < 32, (x.1.val[j]!).val ≤ (sa.val[j]!).val + if j < n then tentAt top.val a.val turned.val j else 0) ∧
    ∀ j < 32, (x.2.val[j]!).val ≤ (sb.val[j]!).val + if j < n then tentAt top.val b.val turned.val j else 0) _ _ _ rfl (by simp)
    ⟨fun _ _ => Nat.le_add_right _ _, fun _ _ => Nat.le_add_right _ _⟩ ?_ ?_
  · rintro i it it' ⟨u, v⟩ hi e ⟨h1, h2⟩
    unfold all_live.steer.add_tents_loop.body
    dsimp only at h1 h2 ⊢; rw [e]; simp only [bind_tc_ok, Std.lift]
    refine spec_bind (array_index u i hi) fun x hx => spec_bind (slice_index a i (by omega)) fun y hy => ?_
    refine spec_bind (slice_index turned i (by omega)) fun z hz => spec_bind (tent_spec _ top) fun s hs => ?_
    refine spec_bind (Array.update_spec u i _ (by simpa using hi)) fun u' hu => ?_
    refine spec_bind (array_index v i hi) fun x' hx' => spec_bind (slice_index b i (by omega)) fun y' hy' => ?_
    refine spec_bind (slice_index turned i (by omega)) fun z' hz' => spec_bind (tent_spec _ top) fun s' hs' => ?_
    refine spec_bind (Array.update_spec v i _ (by simpa using hi)) fun v' hv => (spec_ok _).2 ⟨_, rfl, fun j hj => ?_, fun j hj => ?_⟩
    · rw [add8, hy, hz] at hs
      have := h1 j hj
      have := sat_add8 x s
      dsimp only; rw [hu, array_set _ _ hi]
      by_cases c : j = i.val
      · subst c; rw [if_pos rfl, if_pos (by omega), tentAt, ← hs]; rw [if_neg (by omega), ← hx] at *; omega
      · rw [if_neg c]; split_ifs at * <;> omega
    · rw [add8, hy', hz'] at hs'
      have := h2 j hj
      have := sat_add8 x' s'
      dsimp only; rw [hv, array_set _ _ hi]
      by_cases c : j = i.val
      · subst c; rw [if_pos rfl, if_pos (by omega), tentAt, ← hs']; rw [if_neg (by omega), ← hx'] at *; omega
      · rw [if_neg c]; split_ifs at * <;> omega
  · rintro it ⟨u, v⟩ e ⟨h1, h2⟩
    unfold all_live.steer.add_tents_loop.body
    dsimp only at h1 h2 ⊢; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, sumOf_add fun j hj => by simpa [show j < 32 from hj] using h1 j hj,
      sumOf_add fun j hj => by simpa [show j < 32 from hj] using h2 j hj⟩
/-- n places of an array or a slice from place a on. -/
theorem part_spec {T : Type} [Inhabited T] {N : Usize} (x : Array T N) (a b : Usize) (n : ℕ) (ha : a.val + n ≤ N.val)
    (hb : b.val = a.val + n) : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice T))
      x { start := a, «end» := b } ⦃ s => s.val.length = n ∧ ∀ i < n, s.val[i]! = x.val[a.val + i]! ⦄ :=
  spec_mono (Array.index_SliceIndexRangeUsizeSlice.step x _ (by scalar_tac) (by scalar_tac)) fun s h =>
    ⟨by have := h.2; scalar_tac, fun i hi => by rw [h.1]; exact slice_get _ _ _ _ (by dsimp only; omega) (by scalar_tac)⟩
theorem cut_spec {T : Type} [Inhabited T] (x : Slice T) (a b : Usize) (n : ℕ) (ha : a.val + n ≤ x.val.length)
    (hb : b.val = a.val + n) : core.slice.index.SliceIndexRangeUsizeSlice.index { start := a, «end» := b } x
      ⦃ s => s.val.length = n ∧ ∀ i < n, s.val[i]! = x.val[a.val + i]! ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec _ x (by scalar_tac) (by scalar_tac)) fun s h =>
    ⟨by have := h.2; scalar_tac, fun i hi => by rw [h.1]; exact slice_get _ _ _ _ (by dsimp only; omega) (by scalar_tac)⟩
theorem vec_cut {T : Type} [Inhabited T] (x : alloc.vec.Vec T) (a b : Usize) (n : ℕ) (ha : a.val + n ≤ x.val.length)
    (hb : b.val = a.val + n) : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) x { start := a, «end» := b }
      ⦃ s => s.val.length = n ∧ ∀ i < n, s.val[i]! = x.val[a.val + i]! ⦄ :=
  cut_spec x.slice a b n ha hb
theorem add_row_spec (a b : Array U8 256#usize) (turned : Slice U8) (ht : turned.val.length = 256) (top : U8) (sa sb : Array U8 32#usize) :
    all_live.steer.add_row a b turned top sa sb ⦃ ra rb =>
      sumOf ra ≤ sumOf sa + ∑ i ∈ range 256, tentAt top.val a.val turned.val i ∧
      sumOf rb ≤ sumOf sb + ∑ i ∈ range 256, tentAt top.val b.val turned.val i ⦄ := by
  unfold all_live.steer.add_row all_live.steer.add_row_loop
  refine range_loop _ 8 (fun n (x : Array U8 32#usize × Array U8 32#usize) =>
    sumOf x.1 ≤ sumOf sa + ∑ i ∈ range (32 * n), tentAt top.val a.val turned.val i ∧
    sumOf x.2 ≤ sumOf sb + ∑ i ∈ range (32 * n), tentAt top.val b.val turned.val i) _ _ _ rfl (by simp)
    ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩ ?_ ?_
  · rintro m it it' ⟨u, v⟩ hm e ⟨h1, h2⟩
    unfold all_live.steer.add_row_loop.body
    dsimp only at h1 h2 ⊢; rw [e]; simp only [bind_tc_ok]
    step as ⟨f, hf⟩
    step as ⟨f', hf'⟩
    step as ⟨g, hg⟩
    refine spec_bind (part_spec a f g 32 (by simp; omega) (by omega)) fun s ⟨s1, s2⟩ => ?_
    refine spec_bind (part_spec b f g 32 (by simp; omega) (by omega)) fun s' ⟨s1', s2'⟩ => ?_
    refine spec_bind (cut_spec turned f g 32 (by omega) (by omega)) fun z ⟨z1, z2⟩ => ?_
    refine spec_bind (add_tents_spec s s' z s1 s1' z1 top u v) ?_
    rintro ⟨u', v'⟩ ⟨g1, g2⟩
    have e1 : ∑ i ∈ range 32, tentAt top.val s.val z.val i = ∑ i ∈ range 32, tentAt top.val a.val turned.val (32 * m.val + i) :=
      sum_congr rfl fun i hi => by rw [tentAt, s2 i (mem_range.1 hi), z2 i (mem_range.1 hi), hf]; rfl
    have e2 : ∑ i ∈ range 32, tentAt top.val s'.val z.val i = ∑ i ∈ range 32, tentAt top.val b.val turned.val (32 * m.val + i) :=
      sum_congr rfl fun i hi => by rw [tentAt, s2' i (mem_range.1 hi), z2 i (mem_range.1 hi), hf]; rfl
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩ <;> rw [Nat.mul_succ, sum_range_add] <;> dsimp only at * <;> omega
  · rintro it ⟨u, v⟩ e h
    unfold all_live.steer.add_row_loop.body
    dsimp only at h ⊢; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- The sum of the tents of six rows. -/
def tentSum (top : ℕ) (a : List (Array U8 256#usize)) (column : List (Array U8 768#usize)) (s n : ℕ) : ℕ :=
  ∑ l ∈ range n, ∑ i ∈ range 256, tent top (byteAt a column 0 s l i)
theorem tents_spec (a b : Slice (Array U8 256#usize)) (column : Slice (Array U8 768#usize)) (ha : a.val.length = 6)
    (hb : b.val.length = 6) (hc : column.val.length = 6) (s : Usize) (hs : s.val ≤ 512) (top : U8) :
    all_live.steer.tents a b column s top ⦃ x y => (x.val ≤ tentSum top.val a.val column.val s.val 6 ∧ x.val ≤ 8160) ∧
      y.val ≤ tentSum top.val b.val column.val s.val 6 ∧ y.val ≤ 8160 ⦄ := by
  unfold all_live.steer.tents all_live.steer.tents_loop
  refine spec_bind (range_loop _ 6 (fun n (x : Array U8 32#usize × Array U8 32#usize) =>
    sumOf x.1 ≤ tentSum top.val a.val column.val s.val n ∧ sumOf x.2 ≤ tentSum top.val b.val column.val s.val n)
    (fun x : Array U8 32#usize × Array U8 32#usize =>
      sumOf x.1 ≤ tentSum top.val a.val column.val s.val 6 ∧ sumOf x.2 ≤ tentSum top.val b.val column.val s.val 6) _ _
    (by simpa using ha) (by simp) ⟨(sumOf_zero _).le.trans (Nat.zero_le _), (sumOf_zero _).le.trans (Nat.zero_le _)⟩ ?_ ?_) ?_
  · rintro l it it' ⟨u, v⟩ hl e ⟨h1, h2⟩
    unfold all_live.steer.tents_loop.body
    dsimp only at h1 h2 ⊢; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (slice_index a l (by omega)) fun x hx => spec_bind (slice_index b l (by omega)) fun y hy => ?_
    refine spec_bind (slice_index column l (by omega)) fun z hz => ?_
    step as ⟨g, hg⟩
    refine spec_bind (part_spec z s g 256 (by simp; omega) hg) fun c ⟨c1, c2⟩ => ?_
    refine spec_bind (add_row_spec x y c c1 top u v) ?_
    rintro ⟨u', v'⟩ ⟨g1, g2⟩
    have e1 : ∑ i ∈ range 256, tentAt top.val x.val c.val i = ∑ i ∈ range 256, tent top.val (byteAt a.val column.val 0 s.val l.val i) :=
      sum_congr rfl fun i hi => by rw [tentAt, c2 i (mem_range.1 hi), hx, hz, byteAt, Nat.zero_add]; rfl
    have e2 : ∑ i ∈ range 256, tentAt top.val y.val c.val i = ∑ i ∈ range 256, tent top.val (byteAt b.val column.val 0 s.val l.val i) :=
      sum_congr rfl fun i hi => by rw [tentAt, c2 i (mem_range.1 hi), hy, hz, byteAt, Nat.zero_add]; rfl
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩ <;> unfold tentSum at * <;> rw [sum_range_succ] <;> dsimp only at * <;> omega
  · rintro it ⟨u, v⟩ e h
    unfold all_live.steer.tents_loop.body
    dsimp only at h ⊢; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro ⟨u, v⟩ ⟨h1, h2⟩
    have b1 : sumOf u ≤ 32 * 255 := sumOf_le u
    have b2 : sumOf v ≤ 32 * 255 := sumOf_le v
    refine spec_bind (total_spec u) fun x hx => spec_bind (total_spec v) fun y hy => (spec_ok _).2 ?_
    exact ⟨⟨hx.trans h1, hx.trans b1⟩, hy.trans h2, hy.trans b2⟩
/-- The bound from the tents of lifted rows. -/
theorem tentSum_le {a base : List (Array U8 256#usize)} {column : List (Array U8 768#usize)} {first s cut h x : ℕ} (hc : cut ≤ 127)
    (ha : ∀ l < 6, ∀ i < 256, (at2 a l i).val = ((at2 base (first + l) i).val + cut) % 256)
    (hx : x ≤ tentSum (2 * cut) a column s 6) : 4 * h * x ≤ wholeScore base column first s (cut + h) := by
  refine (Nat.mul_le_mul_left _ hx).trans ?_
  rw [tentSum, wholeScore, mul_sum]
  refine sum_le_sum fun l hl => ?_
  rw [rowScore, mul_sum]
  refine sum_le_sum fun i hi => floor_le ?_
  have e : byteAt a column 0 s l i = (byteAt base column first s l i + cut) % 256 := by
    rw [byteAt, byteAt, Nat.zero_add, ha l (mem_range.1 hl) i (mem_range.1 hi)]; omega
  rw [e]
  exact tent_le hc (Nat.mod_lt _ (by norm_num))
theorem floors_spec (base : Slice (Array U8 256#usize)) (column : Slice (Array U8 768#usize)) (hb : base.val.length = 48)
    (hc : column.val.length = 6) (reach : U8) (hr : reach.val ≤ 127) : all_live.steer.floors base column reach ⦃ r => r.val.length = 4096 ∧
      ∀ p < 4096, (r.val[p]!).val ≤ wholeScore base.val column.val (6 * (p / 512)) (startAt (p % 512)) reach.val ⦄ := by
  have hn : (Slice.len column).val = 6 := by simpa using hc
  unfold all_live.steer.floors all_live.steer.floors_loop
  step as ⟨h, eh⟩
  step as ⟨cut, ec⟩
  refine spec_bind (lift_spec base cut) fun lifted ⟨l1, l2⟩ => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun o ⟨o1, o2⟩ => ?_
  refine range_loop _ 2048 (fun _ (x : alloc.vec.Vec U32) => x.val.length = 4096 ∧
    ∀ p < 4096, (x.val[p]!).val ≤ wholeScore base.val column.val (6 * (p / 512)) (startAt (p % 512)) reach.val) _ _ _ rfl (Nat.zero_le _)
    ⟨o2, fun p hp => ?_⟩ ?_ ?_
  · rw [o1, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos (show p < (4096#usize).val from hp)]; exact Nat.zero_le _
  · rintro p it it' v hp e ⟨h1, h2⟩
    unfold all_live.steer.floors_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    step as ⟨d, ed⟩
    step as ⟨ee, eee⟩
    step as ⟨turn, et⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    rw [hn] at e1 e3
    refine spec_bind (vec_cut lifted i1 i3 6 (by omega) (by omega)) fun a ⟨a1, a2⟩ => ?_
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    rw [hn] at e5 e7
    refine spec_bind (vec_cut lifted i5 i7 6 (by omega) (by omega)) fun b ⟨b1, b2⟩ => ?_
    refine spec_bind (start_spec turn (by omega)) fun s es => ?_
    step as ⟨c', ec'⟩
    step as ⟨top, etop⟩
    refine spec_bind (tents_spec a b column a1 b1 hc s (es ▸ startAt_le (by omega)) top) ?_
    rintro ⟨x, y⟩ ⟨⟨x1, x2⟩, y1, y2⟩
    have hh : (UScalar.cast .U32 h).val = h.val := by scalar_tac
    have m1 : 4 * h.val * x.val ≤ 4 * 42 * 8160 := Nat.mul_le_mul (by omega) x2
    have m2 : 4 * h.val * y.val ≤ 4 * 42 * 8160 := Nat.mul_le_mul (by omega) y2
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (U32.mul_spec (by scalar_tac)) fun k ek => spec_bind (U32.mul_spec (by rw [ek, hh]; scalar_tac)) fun x' ex => ?_
    refine spec_bind (U32.mul_spec (by scalar_tac)) fun k' ek' => spec_bind (U32.mul_spec (by rw [ek', hh]; scalar_tac)) fun y' ey => ?_
    step as ⟨j0, ej0⟩
    step as ⟨j, ej⟩
    refine spec_bind (vec_put' v j (by omega)) ?_
    rintro ⟨_, back⟩ ⟨-, hback⟩
    step as ⟨j1, ej1⟩
    step as ⟨j2, ej2⟩
    step as ⟨j', ej'⟩
    refine spec_bind (vec_put' (back x') j' (by rw [hback, List.length_set]; omega)) ?_
    rintro ⟨_, back'⟩ ⟨-, hback'⟩
    rw [show top.val = 2 * cut.val by omega] at x1 y1
    have fx := tentSum_le (h := h.val) (first := i1.val) (base := base.val) (by omega)
      (fun l hl i hi => by rw [at2, a2 l hl]; exact l2 _ (by omega) i hi) x1
    have fy := tentSum_le (h := h.val) (first := i5.val) (base := base.val) (by omega)
      (fun l hl i hi => by rw [at2, b2 l hl]; exact l2 _ (by omega) i hi) y1
    rw [show cut.val + h.val = reach.val by omega, es] at fx fy
    refine (spec_ok _).2 ⟨_, rfl, by rw [hback', List.length_set, hback, List.length_set, h1], fun m hm => ?_⟩
    rw [hback', get_set _ _ _ _ (by rw [hback, List.length_set]; omega), hback, get_set _ _ _ _ (by omega)]
    split_ifs with c1 c2
    · rw [show 6 * (m / 512) = i5.val by omega, show m % 512 = turn.val by omega, ey, ek', hh]; exact fy
    · rw [show 6 * (m / 512) = i1.val by omega, show m % 512 = turn.val by omega, ex, ek, hh]; exact fx
    · exact h2 m hm
  · rintro it v e h
    unfold all_live.steer.floors_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
end AllLive.Tie.Steer
