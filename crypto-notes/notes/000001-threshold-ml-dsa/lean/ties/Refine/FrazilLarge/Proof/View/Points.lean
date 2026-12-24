import Refine.FrazilLarge.Proof.View.Traces
import Refine.FrazilLarge.Proof.View.Weights
/-! # The calls on points modulo 2^64 -/
noncomputable section
namespace Refine.FrazilLarge.View
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.SeedEngine.Proof Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group)
open large_engine.base (Ring)
open large_engine.points (Terms)
open Common (Bytes Vec)
open Refine.LargeEngine.Proof Refine.LargeEngine.Calls Refine.LargeEngine.Proof.Gauss Finset
variable [W : Fact Words64]

theorem wide_add {a b : U64} {x y : ℤ} (ha : IsScalar .Wide a x) (hb : IsScalar .Wide b y) :
    large_engine.base.Wide.Insts.Large_engineBaseBaseU64.add a b ⦃ r => IsScalar .Wide r (x + y) ⦄ := lawsWide.add nofun a b x y ha hb
theorem wide_mul {a b : U64} {x y : ℤ} (ha : IsScalar .Wide a x) (hb : IsScalar .Wide b y) :
    large_engine.base.Wide.Insts.Large_engineBaseBaseU64.mul a b ⦃ r => IsScalar .Wide r (x * y) ⦄ := lawsWide.mul nofun a b x y ha hb
theorem traces_wide : large_engine.points.traces large_engine.base.Wide.Insts.Large_engineBaseBaseU64 ⦃ r =>
    ∀ k < 15, IsScalar .Wide r.val[k]! (traceAt .Wide k 1) ⦄ :=
  spec_mono (points.traces_spec (ρ := .Wide) _ nofun) fun r h k hk => by
    have l : k < r.val.length := hk.trans_eq r.property.symm
    rw [bang l]; exact h.2 k l nofun
@[step] theorem trace_spec (a : Element) : view.trace a ⦃ r => r.val = traceOf (pointIn a) ⦄ := by
  unfold view.trace view.trace_loop
  refine spec_bind traces_wide fun t ht => ?_
  refine index_loop _ (fun k (o : U64) => IsScalar .Wide o (∑ c ∈ range k, traceAt .Wide c 1 * coord .Wide (pointIn a) c))
    _ _ _ _ (by simp) (scalar_zero _) ?_ ?_
  · rintro c it it' o hc e h
    have hc : c.val < 8 := hc
    simp only [view.trace_loop.body, e, bind_tc_ok, uncurry_apply_pair, aget t c (show _ < 15 by omega), aget a c hc]
    refine spec_bind (wide_mul (ht c (by omega)) (elem_at (pointIn_elem a) hc)) fun x hx => spec_bind (wide_add h hx) fun y hy => ?_
    exact (spec_ok _).2 ⟨_, rfl, by rwa [sum_range_succ]⟩
  · rintro it it' o e h
    simp only [view.trace_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, wide_val (h.congr ?_)⟩
    rw [trace_coords]; simp [LargeEngine.coords]
omit W in
@[step] theorem put_point_spec (a : Element) : view.put_point a ⦃ r => bytes r.val = pointBytes (pointIn a) ⦄ := by
  unfold view.put_point view.put_point_loop
  refine index_loop _ (fun k (o : Array U8 64#usize) => bytes (o.val.take (8 * k)) = (List.range k).flatMap fun c => le 8 (a.val[c]!).val)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro c it it' o hc e h
    have hc : c.val < 8 := hc
    have lo : o.val.length = 64 := o.property
    simp only [view.put_point_loop.body, e, bind_tc_ok, uncurry_apply_pair, aget a c hc, lift]
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    step as ⟨s, back, h1, h2, h3⟩
    step as ⟨u, hu⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.range_succ, List.flatMap_append, ← h, h3, hu, setSlice_eq _ _ (by simp; omega), ← List.append_assoc,
      List.take_left' (by simp; omega), bytes_append, to_slice_val, u64_to_le, hi]
    simp
  · rintro it it' o e h
    simp only [view.put_point_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp)] at h
    rw [h, pointBytes]
    exact List.flatMap_congr fun c hc => by rw [coord_pointIn a (List.mem_range.1 hc), Int.toNat_natCast]
omit W in
@[step] theorem take_point_spec (b : Slice U8) (hb : 64 ≤ b.val.length) : view.take_point b ⦃ r => pointIn r = pointOf (bytes b.val) ⦄ := by
  unfold view.take_point view.take_point_loop view.POINT
  step as ⟨s, hs, ls⟩
  have ls : s.val.length = 64 := ls
  refine index_loop _ (fun k (o : Element × Array U8 8#usize) => ∀ c < k, (o.1.val[c]!).val = number (((bytes b.val).drop (8 * c)).take 8))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro c it it' ⟨o, w⟩ hc e h
    have hc : c.val < 8 := hc
    have lo : o.val.length = 8 := o.property
    simp only [view.take_point_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift, Array.to_slice_mut]
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    step as ⟨u, hu, lu⟩
    step as ⟨v, hv⟩
    rw [aput o c _ hc, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun d hd => ?_⟩
    dsimp only
    rw [Array.set_val_eq, bang_set _ (by omega)]
    split
    · subst_vars
      rw [u64_from_le, Array.from_slice_val _ _ (by simp at lu ⊢; omega), hu, hs, ← bytes_drop, ← bytes_take, List.slice, List.slice]
      simp only [hk, hj, hi, Nat.add_sub_cancel_left, List.drop_zero, List.drop_take, List.take_take]
      congr 3
      simp; omega
    · exact h d (by omega)
  · rintro it it' ⟨o, w⟩ e h
    simp only [view.take_point_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, elem_congr fun c hc => by rw [nats_getD!, h c hc]⟩
theorem add_point (a b : Element) : view.combine_loop0_loop0 ⟨0#usize, 8#usize⟩ a b ⦃ r => pointIn r = pointIn a + pointIn b ⦄ := by
  unfold view.combine_loop0_loop0
  refine spec_mono (fill_loop _ (fun c v => IsScalar .Wide v (coord .Wide (pointIn a) c + coord .Wide (pointIn b) c)) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr => pointIn_eq (row_eight.2 fun c hc => (hr.1 c (by simp) hc).congr (by rw [coord_add, Int.cast_add]))
  · intro c it it' o _ hc e _ h
    have hc : c.val < 8 := hc
    simp only [view.combine_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, aget o c hc, aget b c hc, h c.val (.inr le_rfl)]
    refine spec_bind (wide_add (elem_at (pointIn_elem a) hc) (elem_at (pointIn_elem b) hc)) fun x hx => ?_
    rw [aput o c _ hc, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, hx, rfl⟩
  · intro it it' o e
    simp only [view.combine_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
omit W in
theorem pointIn_zero : pointIn (Array.repeat 8#usize 0#u64) = 0 :=
  pointIn_eq (row_eight.2 fun c hc => by
    rw [coord_zero, Array.repeat_val, bang_replicate _ (show c < (8#usize).val from hc)]; exact scalar_zero _)
@[step] theorem combine_spec (w x : Slice Element) (h : x.val.length ≤ w.val.length) :
    view.combine w x ⦃ r => pointIn r = (List.zipWith (· * ·) (w.val.map pointIn) (x.val.map pointIn)).sum ⦄ := by
  unfold view.combine view.combine_loop0
  refine index_loop _ (fun k (o : Element) => pointIn o = ((List.zipWith (· * ·) (w.val.map pointIn) (x.val.map pointIn)).take k).sum)
    _ _ _ _ (by simp) (by simpa using pointIn_zero) ?_ ?_
  · rintro i it it' o hi e ho
    have hi : i.val < x.val.length := by simpa using hi
    simp only [view.combine_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    refine spec_bind (points.mul_spec (ρ := .Wide) _ nofun _ _ _ _ (pointIn_elem a) (pointIn_elem b)) fun t ht => ?_
    refine spec_bind (add_point o t) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simp; omega), List.sum_append, ← ho, ho', pointIn_eq ht, ha, hb, mul_comm]
    simp
  · rintro it it' o e ho
    simp only [view.combine_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at ho⟩

/-! ## The readers -/
omit W in
theorem gram_loop (t : Array U64 15#usize) (ht : ∀ k < 15, IsScalar .Wide t.val[k]! (traceAt .Wide k 1)) (m : large_engine.base.Matrix)
    (hm : IsMat .Wide m (.zero 8 8)) (hh : m.high.val = []) :
    view.readers_loop0 ⟨0#usize, 64#usize⟩ t m ⦃ r => IsMat .Wide r gram ⦄ := by
  unfold view.readers_loop0
  refine index_loop _ (fun k (o : large_engine.base.Matrix) => o.rows = m.rows ∧ o.cols = m.cols ∧ o.high = m.high ∧ o.at.val.length = 64 ∧
    ∀ j < k, IsScalar .Wide o.at.val[j]! (traceAt .Wide (j / 8 + j % 8) 1)) _ _ _ _ (by simp) ⟨rfl, rfl, rfl, hm.length, by simp⟩ ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2, h3, h4, h5⟩
    have hi : i.val < 64 := hi
    simp only [view.readers_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨k, hk⟩
    rw [aget t k (show _ < 15 by omega), bind_tc_ok]
    step as ⟨old, back, _, hback⟩
    refine ⟨_, rfl, h1, h2, h3, by simp [hback, h4], fun j hj => ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq, bang_set _ (by omega)]
    split
    · subst_vars; rw [← ha, ← hb, ← hk]; exact ht _ (by omega)
    · exact h5 j (by omega)
  · rintro it it' o e ⟨h1, h2, h3, h4, h5⟩
    simp only [view.readers_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, isMat_of_entries (h1 ▸ hm.rows) (h2 ▸ hm.cols) hm.caps h4 (h3 ▸ hh) fun r (hr : r < 8) c (hc : c < 8) => ?_⟩
    have := h5 (r * 8 + c) (show _ < 64 by omega)
    rwa [show (r * 8 + c) / 8 + (r * 8 + c) % 8 = r + c by omega] at this
theorem reader_loop (out : Array Element 5#usize) (m : large_engine.base.Matrix) (M : Mat) (hm : IsMat .Wide m M) (hr : M.rows = 8)
    (hc : M.cols = 8) (b : Usize) (hb : b.val < 5) (row : Element) (f : ℕ → ℤ) (hf : IsRow .Wide row.val f)
    (z : IsRow .Wide (out.val[b.val]!).val fun _ => 0) : view.readers_loop1_loop0 ⟨0#usize, 64#usize⟩ out m b row ⦃ o m' => m' = m ∧
      IsRow .Wide (o.val[b.val]!).val (fun r => ∑ c ∈ range 8, M.val r c * f c) ∧ ∀ j, j ≠ b.val → o.val[j]! = out.val[j]! ⦄ := by
  have lm : m.at.val.length = 64 := by rw [hm.length, hr, hc]
  unfold view.readers_loop1_loop0
  refine index_loop _ (fun k (o : Array Element 5#usize) => IsRow .Wide (o.val[b.val]!).val
    (fun r => ∑ c ∈ range (min 8 (k - 8 * r)), M.val r c * f c) ∧ ∀ j, j ≠ b.val → o.val[j]! = out.val[j]!) _ _ _ _ (by simp)
    ⟨by simpa using z, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    have hi : i.val < 64 := hi
    have lo : o.val.length = 5 := o.property
    obtain ⟨r, e1, hr'⟩ := spec_imp_exists (Usize.div_spec i (y := 8#usize) (by simp))
    obtain ⟨c, e2, hc'⟩ := spec_imp_exists (Usize.rem_spec i (y := 8#usize) (by simp))
    have hr' : r.val = i.val / 8 := hr'
    have hc' : c.val = i.val % 8 := hc'
    simp only [view.readers_loop1_loop0.body, e, e1, e2, bind_tc_ok, uncurry_apply_pair, aget o b hb, aget o.val[b.val]! r (show _ < 8 by omega),
      aget row c (show _ < 8 by omega), vget m.at i (by omega)]
    have entry := hm.entry nofun (r := r.val) (c := c.val) (by omega) (by omega)
    rw [show r.val * M.cols + c.val = i.val by rw [hc]; omega] at entry
    refine spec_bind (wide_mul entry (row_eight.1 hf c (by omega))) fun x hx => ?_
    refine spec_bind (wide_add (row_eight.1 h1 r (by omega)) hx) fun y hy => ?_
    step as ⟨a, back, ha, hback⟩
    rw [aput a r _ (show _ < 8 by omega), bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, row_eight.2 fun d hd => ?_, fun j hj => ?_⟩
    · rw [hback, Array.set_val_eq, bang_set _ (by omega), if_pos rfl, Array.set_val_eq, bang_set _ (by simp; omega)]
      split
      · subst d
        simp only [show min 8 (i.val - 8 * r.val) = c.val by omega] at hy
        rwa [show min 8 (i.val + 1 - 8 * r.val) = c.val + 1 by omega, sum_range_succ]
      · rw [show min 8 (i.val + 1 - 8 * d) = min 8 (i.val - 8 * d) by omega, ha, ← bang (by omega)]
        exact row_eight.1 h1 d hd
    · rw [hback, Array.set_val_eq, bang_set _ (by omega), if_neg hj, h2 j hj]
  · rintro it it' o e ⟨h1, h2⟩
    simp only [view.readers_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, rfl, row_eight.2 fun d hd => ?_, h2⟩
    have := row_eight.1 h1 d hd
    rwa [show min 8 ((64#usize).val - 8 * d) = 8 by simp; omega] at this
@[step] theorem readers_spec : view.readers ⦃ r => AreElems .Wide r.val ((List.range 5).map theta) ⦄ := by
  unfold view.readers
  refine spec_bind traces_wide fun t ht => spec_bind (Matrix.new_spec _ _ (by simp) (by simp)) fun m ⟨hm, hh⟩ => ?_
  refine spec_bind (gram_loop t ht m (hm _) hh) fun g hg => spec_bind (Matrix.inverse_spec _ g gram hg nofun rfl) fun o ho => ?_
  cases o with
  | none => exact (ho gram_unit).elim
  | some k =>
    obtain ⟨-, hk, -⟩ := ho
    simp only [core.option.Option.expect, Result.ofOption, bind_tc_ok]
    unfold view.readers_loop1
    refine index_loop _ (fun n (s : Array Element 5#usize × large_engine.base.Matrix) => s.2 = k ∧
      (∀ b < n, IsElem .Wide s.1.val[b]! (theta b)) ∧ ∀ b < 5, n ≤ b → IsRow .Wide (s.1.val[b]!).val fun _ => 0) _ _ _ _ (by simp)
      ⟨rfl, by simp, fun b hb _ => by
        rw [Array.repeat_val, bang_replicate _ (show b < (5#usize).val from hb)]
        exact row_congr (pointIn_elem _) fun c _ => by rw [pointIn_zero, coord_zero]⟩ ?_ ?_
    · rintro b it it' ⟨o, _⟩ hb e ⟨rfl, h1, h2⟩
      have hb : b.val < 5 := hb
      simp only [view.readers_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
      have row : (if b < 4#usize then Array.index_usize large_engine.points.OUT b else large_engine.points.constant 1#u64) ⦃ r =>
          IsRow .Wide r.val (readRow b.val) ⦄ := by
        unfold readRow
        split <;> rename_i c
        · have c : b.val < 4 := c
          rw [aget large_engine.points.OUT b c, spec_ok]
          exact row_eight.2 fun d _ => by rw [if_pos c, laneOut_eq (ρ := .Wide) nofun, entry, nats_getD!]; exact wide_self _
        · have c : ¬ b.val < 4 := c
          refine spec_mono (points.constant_spec _ _ (scalar_one .Wide)) fun r hr => row_congr hr fun d _ => ?_
          rw [if_neg c, coord_int]; simp
      refine spec_bind row fun r hr => spec_bind (reader_loop o _ _ hk rfl rfl b hb r _ hr (h2 _ hb le_rfl)) ?_
      rintro ⟨o', _⟩ ⟨rfl, h3, h4⟩
      refine (spec_ok _).2 ⟨_, rfl, rfl, fun j hj => ?_, fun j hj hj' => ?_⟩
      · by_cases c : j = b.val
        · subst c; exact elem_of_full (ρ := .Wide) nofun h3
        · rw [h4 j c]; exact h1 j (by omega)
      · rw [h4 j (by omega)]; exact h2 j hj (by omega)
    · rintro it it' ⟨o, _⟩ e ⟨rfl, h1, -⟩
      simp only [view.readers_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, elems_of (by simp) fun i hi => ?_⟩
      have hi : i < 5 := by simpa using hi
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
      exact h1 i hi

end Refine.FrazilLarge.View
