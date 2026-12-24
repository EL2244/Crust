import Refine.PingoHelped.Proof.Ahead.Pads
/-! # Helpers ahead: the values at the places of a prover -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead ControlFlow
variable {Γ : Family}

open Finset
open Refine.Pingo.Cl (push_is)
namespace Vl

theorem add_times_spec {one w} (h1 : Is one w) (x : Slice field.Fe) {v} (hx : Holds x.val v) (out : alloc.vec.Vec field.Fe) {u} (ho : Holds out.val u)
    (hl : u.length + v.length < 2 ^ 31) : values.add_times one x out ⦃ r => Holds r.val (u ++ v.map (w * ·)) ⦄ := by
  unfold values.add_times values.add_times_loop
  have lx := hx.length
  refine index_loop _ (fun k (r : alloc.vec.Vec field.Fe) => Holds r.val (u ++ (v.take k).map (w * ·))) _ _ _ _ (by simp) (by simpa using ho) ?_ ?_
  · intro i it it' r hi e h
    have hi : i.val < x.val.length := by simpa using hi
    simp only [values.add_times_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step with mul_is h1 (ha ▸ hx.get _ hi) as ⟨f, hf⟩
    step with push_is h (by simp; omega) hf as ⟨r', hr⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by omega), List.map_append, ← List.append_assoc]
    rwa [getElem!_pos v _ (by omega)] at hr
  · intro it it' r e h
    simp only [values.add_times_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lx])] at h⟩
theorem add_points_spec (a b : Slice field.Fe) {W Y} (ha : Upto a.val 47 W) (hb : Upto b.val 30 Y) (out : alloc.vec.Vec field.Fe) {u} (ho : Holds out.val u)
    (hl : u.length < 2 ^ 31) : values.add_points a b out ⦃ r => Holds r.val (u ++ [∑ m ∈ range 30, W (16 + m) * Y m]) ⦄ := by
  unfold values.add_points values.add_points_loop
  refine spec_bind (Pₘ := fun s => Is s (∑ m ∈ range 30, W (16 + m) * Y m)) ?_ fun s hs => push_is ho hl hs
  refine index_loop _ (fun k s => Is s (∑ m ∈ range k, W (16 + m) * Y m)) _ _ _ _ (by simp) (by simpa using zero_is) ?_ ?_
  · intro m it it' s hm e h
    have hm : m.val < 30 := by simpa [fold.POINTS] using hm
    simp only [values.add_points_loop.body, e, bind_tc_ok, show fold.WIDE = 16#usize by simp [fold.WIDE]]
    step as ⟨i, hi⟩
    step with ha.slice i (by omega) as ⟨f, hf⟩
    step with hb.slice m hm as ⟨g, hg⟩
    step with mul_is hf hg as ⟨y, hy⟩
    step with add_is h hy as ⟨s', hs⟩
    exact ⟨_, rfl, by rw [sum_range_succ, ← hi]; exact hs⟩
  · intro it it' s e h
    simp only [values.add_points_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [fold.POINTS] using h⟩
theorem add_rows_spec (a b : Slice field.Fe) {W X} (ha : Upto a.val 47 W) (hb : Upto b.val 257 X) (out : alloc.vec.Vec field.Fe) {u} (ho : Holds out.val u)
    (hl : u.length < 2 ^ 30) : values.add_rows a b out ⦃ r =>
      Holds r.val (u ++ (List.range 17).map fun r => ∑ i ∈ range 16 with 16 * r + i < 257, W i * X (16 * r + i)) ⦄ := by
  unfold values.add_rows values.add_rows_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec field.Fe) => Holds r.val (u ++ (List.range k).map fun r => ∑ i ∈ range 16 with 16 * r + i < 257, W i * X (16 * r + i)))
    _ _ _ _ (by simp) (by simpa using ho) ?_ ?_
  · intro row it it' r hr e h
    have hr : row.val < 17 := by simpa [fold.ROWS_OF_A] using hr
    simp only [values.add_rows_loop0.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun s => Is s (∑ i ∈ range 16 with 16 * row.val + i < 257, W i * X (16 * row.val + i))) ?_ fun s hs => ?_
    · unfold values.add_rows_loop0_loop0
      refine index_loop _ (fun k s => Is s (∑ i ∈ range k with 16 * row.val + i < 257, W i * X (16 * row.val + i))) _ _ _ _ (by simp) (by simpa using zero_is) ?_ ?_
      · intro i it it' s hi e g
        have hi : i.val < 16 := by simpa [fold.WIDE] using hi
        simp only [values.add_rows_loop0_loop0.body, e, bind_tc_ok, show fold.WIDE = 16#usize by simp [fold.WIDE], show params.DIM = 257#usize by simp [params.DIM]]
        step as ⟨j, hj⟩
        step as ⟨k, hk⟩
        rw [range_add_one, filter_insert]
        split
        · rename_i d
          have d : k.val < 257 := d
          step with ha.slice i (by omega) as ⟨f, hf⟩
          step as ⟨j', hj'⟩
          step as ⟨k', hk'⟩
          step with hb.slice k' (by omega) as ⟨y, hy⟩
          step with mul_is hf hy as ⟨t, ht⟩
          step with add_is g ht as ⟨s', hs⟩
          exact ⟨_, rfl, by rw [if_pos (by omega), sum_insert (by simp), add_comm, show 16 * row.val + i.val = k'.val by omega]; exact hs⟩
        · rename_i d
          have d : ¬ k.val < 257 := d
          exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (by omega)]; exact g⟩
      · intro it it' s e g
        simp only [values.add_rows_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by simpa [fold.WIDE] using g⟩
    · step with push_is h (by simp; omega) hs as ⟨r', k⟩
      exact ⟨_, rfl, by rw [List.range_succ, List.map_append, ← List.append_assoc]; exact k⟩
  · intro it it' r e h
    simp only [values.add_rows_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [fold.ROWS_OF_A] using h⟩
theorem upto_range {l n} {g : ℕ → F} (h : Holds l ((List.range n).map g)) : Upto l n g :=
  h.upto.congr (by simp) fun i hi => by simp [hi]
theorem holds_drop {l n} {g : ℕ → F} (h : Holds l ((List.range n).map g)) (k : ℕ) : Holds (l.drop k) ((List.range (n - k)).map fun i => g (k + i)) :=
  ⟨fun x hx => h.1 x (List.mem_of_mem_drop hx), by
    rw [List.map_drop, h.2]; exact List.ext_getElem (by simp) fun i _ _ => by simp⟩
theorem add_masks_spec (coin : Bool) {one w} (h1 : Is one w) (a e l y : Slice field.Fe) {W X Y} (ha : coin = true → Upto a.val 47 W)
    (he : Holds e.val ((List.range 258).map X)) (hl : Holds l.val ((List.range 53).map fun i => X (258 + i)))
    (hy : Holds y.val ((List.range (if coin then 41 else 19)).map Y)) (out : alloc.vec.Vec field.Fe) {u} (ho : Holds out.val u) (lu : u.length < 2 ^ 20) :
    values.add_masks coin one a e l y out ⦃ r => Holds r.val (u ++ if coin then
      (List.range 17).map (fun r => ∑ i ∈ range 16 with 16 * r + i < 257, W i * X (16 * r + i)) ++ (List.range 54).map (fun e => w * X (257 + e)) ++
        [∑ m ∈ range 30, W (16 + m) * Y m] ++ (List.range 11).map fun m => w * Y (30 + m)
      else (List.range 311).map (w * X ·) ++ (List.range 19).map (w * Y ·)) ⦄ := by
  unfold values.add_masks
  have le : e.val.length = 258 := by simpa using he.length
  have ly := hy.length
  cases coin
  · simp only [Bool.false_eq_true, if_false] at hy ⊢
    step with add_times_spec h1 e he out ho (by simp; omega) as ⟨r1, k1⟩
    step with add_times_spec h1 l hl r1 k1 (by simp; omega) as ⟨r2, k2⟩
    refine spec_mono (add_times_spec h1 y hy r2 k2 (by simp; omega)) fun r k => ?_
    rw [show 311 = 258 + 53 from rfl, List.range_add]
    simpa only [List.map_map, List.map_append, List.append_assoc, Function.comp_def] using k
  · simp only [if_true, List.length_map, List.length_range] at hy ly ⊢
    simp only [show params.DIM = 257#usize by simp [params.DIM], show fold.POINTS = 30#usize by simp [fold.POINTS]]
    step with add_rows_spec a e (ha rfl) ((upto_range he).congr (by omega) fun _ _ => rfl) out ho (by omega) as ⟨r1, k1⟩
    step as ⟨s, hs, _⟩
    step with add_times_spec h1 s (hs ▸ holds_drop he 257) r1 k1 (by simp; omega) as ⟨r2, k2⟩
    step with add_times_spec h1 l hl r2 k2 (by simp; omega) as ⟨r3, k3⟩
    step with add_points_spec a y (ha rfl) ((upto_range hy).congr (by omega) fun _ _ => rfl) r3 k3 (by simp; omega) as ⟨r4, k4⟩
    step as ⟨s1, hs1, _⟩
    refine spec_mono (add_times_spec h1 s1 (hs1 ▸ holds_drop hy 30) r4 k4 (by simp; omega)) fun r k => ?_
    rw [show 54 = 1 + 53 from rfl, List.range_add]
    simpa only [List.map_map, List.map_append, List.append_assoc, Function.comp_def, ← Nat.add_assoc] using k

variable {R : Rig Γ} {p : engine.Parts} {Z : Form} {z : Sizes} (c : Rigged R p Z z)
include c
theorem points_at {t l} (h : Named t l) (a : Place Γ) (o : Usize) (ho : o.val = a) (pid : Digest) (s i : Usize) (hi : i.val = R.K.party a) (m : Slice U8)
    (hm : ∀ k ∈ nats m.val, k ≤ 63) (hl : m.length < 2 ^ 16) (n : Usize) (hn : n.val < 2 ^ 16) {β} (k : alloc.vec.Vec U8 → Result β) {Q : β → Prop}
    (hk : ∀ v : alloc.vec.Vec U8, seeds.Seeds.points p.seeds o t v.deref m n ⦃ r => let f := R.K.ofSet l (input (bytes pid.val) [s.val, R.K.party a])
      Holds r.ints.val ((List.range m.length).map fun e => pointOf R a fun U => piece (f U) (nats m.val) e) ∧
      Holds r.fields.val ((List.range n.val).map fun e => pointOf R a fun U => element (f U) (nats m.val) e) ⦄ → k v ⦃ Q ⦄) :
    (names.input pid (Array.make 2#usize [s, i]).to_slice >>= k) ⦃ Q ⦄ := by
  refine spec_bind (input_spec c.words pid _ (by simp)) fun v hv => hk v ?_
  have ev : bytes v.val = input (bytes pid.val) [s.val, R.K.party a] := by rw [hv, ← hi]; simp [nats]
  have lv : v.val.length = 68 := by simpa [input, two] using congrArg List.length ev
  have := (masked c.laws c.words _ _ _ _ _ _ _ c.counts c.seeds t l v.deref m n h (by simp [lv]) (fun k hk => hm _ (List.mem_map_of_mem hk)) hl hn).2.1 a o ho
  rwa [deref_val, ev] at this
theorem kappa_points_spec (pid : Digest) (a : Place Γ) (o : Usize) (ho : o.val = a) : values.kappa_points p pid o ⦃ r =>
    Holds r.ints.val ((List.range 128).map fun t => pointOf R a fun U => R.K.kappaPieces (bytes pid.val) 0 a t U) ⦄ := by
  unfold values.kappa_points
  step with c.set_spec a o ho as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  have e : nats names.KAPPA_SIZES.to_slice.val = List.replicate 128 Relation.kappaSize := by rw [to_slice_val]; exact tabled.2.2.2.2.2.2.2
  refine points_at c (t := values.KAPPA_MASK) (l := "pingo/kappa") (by unfold values.KAPPA_MASK; exact named' _ (by simp)) a o ho pid 0#usize i hi
    names.KAPPA_SIZES.to_slice (fun k hk => by rw [e] at hk; rw [List.eq_of_mem_replicate hk]; decide) (by simp) 0#usize (by simp) _
    fun v hv => spec_mono hv fun r hr => ?_
  have := hr.1
  rw [e] at this
  simpa [Pingo.Signer.kappaPieces] using this
theorem early_points_spec (pid : Digest) (s : Usize) (a : Place Γ) (o : Usize) (ho : o.val = a) : values.early_points p pid s o ⦃ r =>
    Holds r.ints.val ((List.range 258).map fun e => pointOf R a fun U => entryPiece R (bytes pid.val) s.val a e U) ⦄ := by
  unfold values.early_points
  step with c.set_spec a o ho as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  obtain ⟨t, et, ht⟩ := spec_imp_exists sizes_eq
  have lf := LEAF_val
  obtain ⟨m, em, hm⟩ : ∃ m : Slice U8, core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := params.LEAF } t.to_slice = ok m ∧ nats m.val = sizes.take 258 := by
    refine spec_imp_exists (P := fun m : Slice U8 => nats m.val = sizes.take 258) ?_
    have : ({ «end» := params.LEAF } : core.ops.range.RangeTo Usize).end.val ≤ t.to_slice.length := by show params.LEAF.val ≤ _; simp; omega
    step as ⟨m, hm, _⟩
    rw [hm, ← ht, lf]; simp [nats, List.map_take, List.slice]
  have lm : m.length = 258 := by simpa [sizes_length] using congrArg List.length hm
  simp only [et, em, bind_tc_ok]
  refine points_at c (t := values.EARLY) (l := "pingo/early") (by unfold values.EARLY; exact named' _ (by simp)) a o ho pid s i hi m
    (fun k hk => sizes_small _ (List.mem_of_mem_take (hm ▸ hk))) (by omega) 0#usize (by simp) _ fun v hv => spec_mono hv fun r hr => ?_
  have := hr.1
  rw [hm, lm] at this
  refine ⟨this.1, this.2.trans (List.map_congr_left fun e he => ?_)⟩
  simp only [entryPiece, if_pos (List.mem_range.1 he)]
theorem late_points_spec (pid : Digest) (s : Usize) (a : Place Γ) (o : Usize) (ho : o.val = a) (n : Usize) (hn : n.val < 2 ^ 16) :
    values.late_points p pid s o n ⦃ r =>
      Holds r.ints.val ((List.range 53).map fun e => pointOf R a fun U => entryPiece R (bytes pid.val) s.val a (258 + e) U) ∧
      Holds r.fields.val ((List.range n.val).map fun m => pointOf R a (fieldPiece R (bytes pid.val) s.val a m)) ⦄ := by
  unfold values.late_points
  step with c.set_spec a o ho as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  obtain ⟨t, et, ht⟩ := spec_imp_exists sizes_eq
  have lf := LEAF_val
  obtain ⟨m, em, hm⟩ : ∃ m : Slice U8, core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := params.LEAF } t.to_slice = ok m ∧ nats m.val = sizes.drop 258 := by
    refine spec_imp_exists (P := fun m : Slice U8 => nats m.val = sizes.drop 258) ?_
    have : ({ start := params.LEAF } : core.ops.range.RangeFrom Usize).start.val ≤ t.to_slice.length := by show params.LEAF.val ≤ _; simp; omega
    step as ⟨m, hm, _⟩
    rw [hm, ← ht, lf]; simp [nats, List.map_drop]
  have lm : m.length = 53 := by simpa [sizes_length] using congrArg List.length hm
  simp only [et, em, bind_tc_ok]
  refine points_at c (t := values.LATE) (l := "pingo/late") (by unfold values.LATE; exact named' _ (by simp)) a o ho pid s i hi m
    (fun k hk => sizes_small _ (List.mem_of_mem_drop (hm ▸ hk))) (by omega) n hn _ fun v hv => spec_mono hv fun r hr => ?_
  rw [hm, lm] at hr
  exact ⟨by simpa [entryPiece] using hr.1, hr.2⟩
theorem term_spec {β} (k : field.Fe → Result β) {Q : β → Prop} (hk : ∀ w, Is w (Γ.places.weight R.K.j) → k w ⦃ Q ⦄) : (do
    let y ← seeds.lagrange p.set.len
    let w ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) y p.place
    k w) ⦃ Q ⦄ := by
  have := c.place; have := R.K.j.2
  step with Sd.lagrange_spec c.counts p.set.len (by simpa using c.set.1) c.facts.2.2.2.1 as ⟨y, hy⟩
  have ly : y.val.length = Γ.row.T := by simpa using hy.length
  step as ⟨w, hw⟩
  refine hk w (hw ▸ (hy.get _ _).congr ?_)
  rw [getElem!_pos _ _ (by simp; omega)]
  simp [c.place]

end Vl

end Refine.PingoHelped.Ahead
