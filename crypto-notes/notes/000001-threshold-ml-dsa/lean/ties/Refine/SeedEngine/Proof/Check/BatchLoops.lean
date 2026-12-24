import Refine.SeedEngine.Proof.Check.BatchMath
import Refine.SeedEngine.Proof.Check.BatchWhole
/-! # The loops over the lines of a ring -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Checks R} {good : T → Prop} {el : T → R} {al : Bool}
variable {P : Plan} {f : Folds} {x : Mem} {w : List R} {B : check.Big T} {s : store.Store}

theorem formWires_mem {F : Form} {p : Wire × Wire} (h : p ∈ F.products.val) : p.1.val ∈ formWires F ∧ p.2.val ∈ formWires F :=
  ⟨List.mem_append_left _ (List.mem_flatMap.2 ⟨p, h, by simp⟩), List.mem_append_left _ (List.mem_flatMap.2 ⟨p, h, by simp⟩)⟩
theorem small_facts (hf : All.FitsAs C P f al) (rg : Rings C) (ht : RowsThere P f x) {k : ℕ} (hk : k < f.small.val.length) :
    let L := line P (order f)[k]!
    Small C P x L ∧ More C P x (1 + f.further.val.length) L ∧ L.slot ≠ none ∧ cellOf al L < 1 + f.further.val.length ∧
      (L.form.star ≠ none → slotOf L = 0) := by
  intro L
  have m := order_mem (f := f) (k := k) (by rw [order_length]; omega)
  have r : L.ring = C.small := (small_in hf hk).2
  obtain ⟨d, p, o⟩ := hf.lines _ m
  obtain ⟨t1, t2, t3⟩ := ht.1 _ m
  obtain ⟨t4, t5⟩ := ht.2.2.2 _ m
  change match L.slot with | some s => _ | none => _ at o
  cases e : L.slot with
  | none => rw [e] at o; exact absurd (r.symm.trans o.1) rg.ne
  | some a =>
    rw [e] at o
    obtain ⟨o1, o0, o2, o3, o4⟩ := o
    have es : slotOf L = a.val := by simp [slotOf, e]
    have pb : ∀ c ∈ L.parts.val, (node P c.val).slot.val < 1 + f.further.val.length := fun c h => by
      cases al
      · exact (p c h).2.2
      · exact absurd h (by rw [show L.parts.val = [] from (hf.bare rfl _ m).1]; simp)
    have cb : cellOf al L < 1 + f.further.val.length := by
      cases al
      · rw [show cellOf false L = a.val from es]; exact o1
      · simp [cellOf]
    exact ⟨⟨r, count_lt hf m, ⟨r ▸ o2, fun w h => t1 w (List.mem_append_left _ h)⟩, fun a h => ⟨r ▸ o3 a h, t2 a h⟩,
      fun a h => ⟨r ▸ o4 a h, t3 a h⟩, fun w h => t1 w (List.mem_append_right _ h)⟩,
      ⟨fun c h => ⟨(d c h).2, t5 c h⟩, fun c h => ⟨r ▸ (p c h).2.1, pb c h, t4 c h⟩⟩, by simp, cb, fun k => es ▸ o0 (.inr k)⟩
theorem whole_facts (hf : All.FitsAs C P f al) (ne : C.small ≠ C.whole) (ht : RowsThere P f x) {k : ℕ} (hk : k < f.whole.val.length) :
    Whole C P x (1 + f.further.val.length) (line P (order f)[f.small.val.length + k]!) := by
  have m := order_mem (f := f) (k := f.small.val.length + k) (by rw [order_length]; omega)
  have r := (whole_in hf hk).2
  obtain ⟨-, -, o⟩ := hf.lines _ m
  have bare := fun a => (hf.bare a _ m).2
  obtain ⟨t0, t2, t3⟩ := ht.1 _ m
  have t1 := fun w h => t0 w (List.mem_append_left _ h)
  generalize line P (order f)[f.small.val.length + k]! = L at *
  have lin : ∀ a ∈ L.form.linear, a.val ∈ formWires L.form := fun a h => List.mem_append_right _ (by rw [Option.mem_def.1 h]; simp)
  cases e : L.slot with
  | none =>
    rw [e] at o
    obtain ⟨-, o1, o2, -, o3, o4, a, ha, c, o5, o6⟩ := o
    obtain rfl : al = false := by cases al; exacts [rfl, absurd e (bare rfl)]
    have o6 : 1 + f.further.val.length ≤ c := o6
    refine ⟨⟨r, ne⟩, by simp [o2], fun b hb => ⟨t1 _ (lin b hb), c, ?_, by omega, fun _ => o6⟩, by simp [o3], by simp [o4],
      .inl ⟨e, o1, o3, o4⟩⟩
    obtain rfl : a = b := Option.mem_unique ha hb
    exact r ▸ o5
  | some a =>
    rw [e] at o
    obtain ⟨-, o1, o2, o3, o4⟩ := o
    rw [r] at o2 o3 o4
    exact ⟨⟨r, ne⟩, fun p h => have m := formWires_mem h; ⟨⟨o2.2.2 _ m.1, t1 _ m.1⟩, o2.2.2 _ m.2, t1 _ m.2⟩,
      fun b hb => ⟨t1 _ (lin b hb), _, o2.2.2 _ (lin b hb), le_rfl, fun h => by simp [e] at h⟩, fun a h => ⟨o3 a h, t2 a h⟩,
      fun a h => ⟨o4 a h, t3 a h⟩, .inr ⟨a, e, o1 (.inl r)⟩⟩
theorem star_at (h : BigLaws C good el B) (hP : All.Base P) (hs : Stands P s x) {i n} (hL : Small C P x (line P i))
    (fit : All.LineFits C P n (line P i)) (w : Slice T) (u v : alloc.vec.Vec T) (hw : ∀ a ∈ w.val, good a) (hc : takes C P i ≤ w.val.length)
    (lu : u.val.length < 2 ^ 60) (lv : v.val.length < 2 ^ 60) : B.star s (line P i) w u v ⦃ u' v' =>
      Grows good el u.val u'.val (starLefts C x.points (line P i, w.val.map el)) ∧
      Grows good el v.val v'.val (starRights C x.points (line P i, w.val.map el)) ⦄ := by
  cases c : (line P i).dot with
  | none => exact h.star P s x hP hs _ w u v hL hw (by rwa [takes, c, Option.elim_none, if_pos hL.ring] at hc) lu lv
  | some d =>
    have e := (fit.1 d c).2.alone.2.1
    rw [h.starless _ _ _ _ _ e]
    exact (spec_ok _).2 (by simp only [starLefts, starRights, e]; exact ⟨grows_nil _, grows_nil _⟩)

/-- The weights and the first weight of each line. -/
structure Drawn (C : Checks R) (good : T → Prop) (el : T → R) (P : Plan) (f : Folds) (w : List R) (ws : alloc.vec.Vec T)
    (ss : alloc.vec.Vec Usize) : Prop where
  length : w.length = every C P f
  weights : Are good el ws.val w
  starts : nats ss.val = (List.range (order f).length).map (start C P f)
variable {ws : alloc.vec.Vec T} {ss : alloc.vec.Vec Usize}
theorem Drawn.at (h : Drawn C good el P f w ws ss) (k : Usize) (hk : k.val < (order f).length) :
    ss.index_usize k ⦃ a => a.val = start C P f k.val ⦄ := by
  have l : ss.val.length = (order f).length := by rw [← nats_length, h.starts]; simp
  step as ⟨a, e⟩
  have := congrArg (·[k.val]?) h.starts
  simpa [nats, hk, l, e] using this
theorem Drawn.from (h : Drawn C good el P f w ws ss) {k : ℕ} (hk : k < (order f).length) (a : Usize) (e : a.val = start C P f k) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) ws ⟨a⟩ ⦃ r =>
      Are good el r.val (weighed C P f w k).2 ∧ takes C P (order f)[k]! ≤ r.val.length ⦄ := by
  have l := h.weights.length
  have l' := h.length
  have s1 := start_succ (C := C) (P := P) hk
  have s2 := start_le (C := C) (P := P) (f := f) (k + 1)
  step as ⟨r, er, lr⟩
  exact ⟨by rw [er, e]; exact h.weights.drop _, by scalar_tac⟩
theorem small_line (hf : All.FitsAs C P f al) (k : Usize) (hk : k.val < f.small.val.length) :
    (do let a ← f.small.index_usize k; P.lines.index_usize a) ⦃ L => L = line P (order f)[k.val]! ⦄ := by
  step as ⟨a, ea⟩
  have ea' : a.val = (order f)[k.val]! := by rw [order_small hk, ea]
  exact spec_mono (line_at a (ea' ▸ (small_in hf hk).1)) fun L e => ea' ▸ e
theorem whole_line (hf : All.FitsAs C P f al) (k : Usize) (hk : k.val < f.whole.val.length) :
    (do let a ← f.whole.index_usize k; P.lines.index_usize a) ⦃ L => L = line P (order f)[f.small.val.length + k.val]! ⦄ := by
  step as ⟨a, ea⟩
  have ea' : a.val = (order f)[f.small.val.length + k.val]! := by rw [order_whole hk, ea]
  exact spec_mono (line_at a (ea' ▸ (whole_in hf hk).1)) fun L e => ea' ▸ e

theorem bind_two {α β γ : Type} {a : Result α} {g : α → Result β} {k : β → Result γ} {p : β → Prop} {post : γ → Prop}
    (h : (do let u ← a; g u) ⦃ p ⦄) (hk : ∀ v, p v → k v ⦃ post ⦄) : (do let u ← a; let v ← g u; k v) ⦃ post ⦄ := by
  rw [← bind_assoc]; exact spec_bind h hk

theorem loop0_spec (W : Words64) (h : BigLaws C good el B) (hP : All.Base P) (hf : All.FitsAs C P f al) (hs : Stands P s x) (ht : RowsThere P f x)
    (hd : Drawn C good el P f w ws ss) (folded : Bool) (sums : alloc.vec.Vec T) (hg : Tally good el sums.val (1 + f.further.val.length) fun _ => 0) :
    check.Side.batch_loop0 B ⟨0#usize, f.small.len⟩ P f.small al s ws ss folded (.new _) sums 1#usize ⦃ r => r.1 = P ∧
      r.2.1.val.map view = (if folded then entriesTo C P f f.small.val.length else []) ∧
      Tally good el r.2.2.1.val (1 + f.further.val.length) (fun a =>
        ((smalls C P f w).map fun l => (if cellOf al l.1 = a then own C x folded l else 0) + partsIn C P x a l).sum) ∧
      r.2.2.2.val ≤ 1 + starsTo P f f.small.val.length + dotsTo P f f.small.val.length ⦄ := by
  have um := umax W
  have hc := cap_eq
  obtain ⟨⟨pk, epk, vpk⟩, p0, -, ne⟩ := h.pack
  have ev := every_lt hf p0
  have cs := costs_lt hf p0
  unfold check.Side.batch_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec check.Entry × alloc.vec.Vec T × Usize) =>
    r.1.val.map view = (if folded then entriesTo C P f k else []) ∧ Tally good el r.2.1.val (1 + f.further.val.length) (fun a =>
      (((List.range k).map (weighed C P f w)).map fun l => (if cellOf al l.1 = a then own C x folded l else 0) + partsIn C P x a l).sum) ∧
      r.2.2.val ≤ 1 + starsTo P f k + dotsTo P f k) _ _ _ _ (by simp) ⟨by simp [entriesTo], by simpa using hg, by simp [starsTo, dotsTo]⟩ ?_ ?_
  · rintro k it it' ⟨es, sm, wh⟩ hk ek ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hk : k.val < f.small.val.length := by simpa using hk
    have hk' : k.val < (order f).length := by rw [order_length]; omega
    obtain ⟨f1, f2, -, f5, -⟩ := small_facts hf h.rings ht hk
    have fit := hf.lines _ (order_mem hk')
    have n4 := dotsTo_succ (P := P) (f := f) k.val
    have n5 : dotsTo P f (k.val + 1) ≤ dotsTo P f f.small.val.length := sum_range_le _ hk
    have n1 := starsTo_succ (P := P) (f := f) k.val
    have n2 : starsTo P f (k.val + 1) ≤ starsTo P f f.small.val.length := sum_range_le _ hk
    have n3 := singles_eq (P := P) (f := f) h.grouping
    have s1 := start_succ (C := C) (P := P) hk'
    have s2 := start_le (C := C) (P := P) (f := f) (k.val + 1)
    simp only [check.Side.batch_loop0.body, ek, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, lift,
      alloc.vec.Vec.deref_mut]
    refine bind_two (small_line hf k hk) fun L eL => ?_
    subst eL
    refine spec_bind (hd.at k hk') fun a ea => spec_bind (hd.from hk' a ea) fun sl hsl => ?_
    refine spec_bind (add_small_spec W h hP hs f1 fit f2 sl _ folded al hsl.1 hsl.2 h2 f5) fun r hr => ?_
    have hr' : Tally good el r.val (1 + f.further.val.length) fun a =>
        (((List.range (k.val + 1)).map (weighed C P f w)).map fun l => (if cellOf al l.1 = a then own C x folded l else 0) + partsIn C P x a l).sum :=
      hr.congr fun a _ => by rw [List.range_succ, List.map_append, List.map_append, List.sum_append]; simp [weighed]
    have tail : ∀ (es : alloc.vec.Vec check.Entry) (sm : alloc.vec.Vec T) (wh : Usize), wh.val ≤ 1 + starsTo P f k.val + dotsTo P f (k.val + 1) →
        (match (line P (order f)[k.val]!).form.star with
          | none => ok (cont (it', es, sm, wh))
          | some p => do
            let i3 ← Plan.count P p.2
            let wh' ← wh + i3
            ok (cont (it', es, sm, wh')) : Result (ControlFlow _ (Plan × alloc.vec.Vec check.Entry × alloc.vec.Vec T × Usize)))
          ⦃ r => ∃ wh' : Usize, r = cont (it', es, sm, wh') ∧ wh'.val ≤ 1 + starsTo P f (k.val + 1) + dotsTo P f (k.val + 1) ⦄ := fun es sm wh e => by
      rw [starLanes] at n1
      have ok := f1.form.1.1
      cases c : (line P (order f)[k.val]!).form.star with
      | none => rw [c] at n1; exact (spec_ok _).2 ⟨_, rfl, by simp at n1; omega⟩
      | some a =>
        rw [c] at n1
        obtain ⟨_, ⟨lt, -⟩, -⟩ := ok a c
        refine spec_bind (count_spec P a.2 lt) fun i ei => ?_
        have : i.val = (node P a.2.val).count.val := by rw [ei]
        simp only [Option.elim] at n1
        step as ⟨y, ey⟩
        exact ⟨_, rfl, by omega⟩
    cases folded
    · simp only [Bool.false_eq_true, if_false, bind_tc_ok, uncurry_apply_pair]
      refine spec_mono (tail _ _ _ (by omega)) ?_
      rintro _ ⟨wh', rfl, e⟩
      exact ⟨_, rfl, by simpa using h1, hr', e⟩
    · simp only [if_true, bind_assoc, epk, bind_tc_ok, uncurry_apply_pair] at h1 ⊢
      step as ⟨g, eg⟩
      have eg' : g.val = upto (line P (order f)[k.val]!).count.val C.pack := by rw [eg, vpk, upto]
      step with hd.at k hk' as ⟨a', ea'⟩
      have le := congrArg List.length h1
      have lk := sum_range_le (fun k => cost C P (order f)[k]!) (show k.val + 1 ≤ _ from hk)
      rw [← groups_eq h.grouping, List.range_succ, List.map_append, List.sum_append, ← entriesTo_length hf hk.le, ← le, List.length_map] at lk
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost_small hf hk, ← eg'] at lk
      have := upto_le (line P (order f)[k.val]!).count.val p0
      have := f1.count
      step with add_entries_spec (line P (order f)[k.val]!) g a' es (by omega) (by omega) as ⟨es', ees⟩
      step with joined_at W fit as ⟨z, ez⟩
      step as ⟨wh', ewh⟩
      refine spec_mono (tail _ _ wh' (by omega)) ?_
      rintro _ ⟨wh2, rfl, e⟩
      refine ⟨_, rfl, ?_, hr', e⟩
      rw [ees, h1, entriesTo, entriesTo, List.range_succ, List.flatMap_append, eg', ea']; simp
  · rintro it it' ⟨es, sm, wh⟩ ek h
    simp only [check.Side.batch_loop0.body, ek, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa [smalls] using h⟩

theorem loop1_spec (W : Words64) (h : BigLaws C good el B) (hf : All.FitsAs C P f al) (a : Usize) (ha : a.val ≤ 1 + starsTo P f f.small.val.length + dotsTo P f f.small.val.length) :
    check.Side.batch_loop1 ⟨0#usize, f.whole.len⟩ P f.whole a ⦃ r => r.1 = P ⦄ := by
  have um := umax W
  have hc := cap_eq
  obtain ⟨-, p0, -, ne⟩ := h.pack
  have cs := costs_lt hf p0
  unfold check.Side.batch_loop1
  refine index_loop _ (fun k (r : Usize) => r.val = a.val + ((List.range k).map fun k => cost C P (order f)[f.small.val.length + k]!).sum)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' r hk ek hr
    have hk : k.val < f.whole.val.length := by simpa using hk
    have lk := sum_range_le (fun k => cost C P (order f)[f.small.val.length + k]!) (show k.val + 1 ≤ _ from hk)
    have := singles_eq (P := P) (f := f) h.grouping
    rw [List.range_succ, List.map_append, List.sum_append] at lk ⊢
    have tk : cost C P (order f)[f.small.val.length + k.val]! = _ * _ :=
      congrArg (· * _) (takes_whole (hf.lines _ (order_mem (by rw [order_length]; omega))) (whole_in hf hk).2 ne)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tk] at lk ⊢
    simp only [check.Side.batch_loop1.body, ek, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    refine bind_two (whole_line hf k hk) fun L eL => bind_two (whole_line hf k hk) fun L' eL' => ?_
    rw [eL', ← eL]
    rw [← eL] at lk
    step as ⟨c, ec⟩
    step as ⟨d, ed⟩
    exact ⟨_, rfl, by rw [ed, ec, hr, vec_len_val]; omega⟩
  · intro it it' r ek _
    simp only [check.Side.batch_loop1.body, ek, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩

theorem star_length (ln : Lanes C) (hs : Stands P s x) {i : ℕ} (hL : Small C P x (line P i)) (w : List R) :
    (starRights C x.points (line P i, w)).length = starLanes P i := by
  unfold starRights starLanes
  cases c : (line P i).form.star with
  | none => rfl
  | some a =>
    obtain ⟨_, ⟨lt, r, -⟩, -⟩ := hL.form.1.1 a c
    have := hs.point lt
    rw [r] at this
    simpa using (ln _ _ _ _ _ this).2 (hL.star _ (by simp [starWires, c]))
theorem loop2_spec (h : BigLaws C good el B) (hP : All.Base P) (hf : All.FitsAs C P f al) (hs : Stands P s x) (ht : RowsThere P f x)
    (hd : Drawn C good el P f w ws ss) (u v : alloc.vec.Vec T) (hu : u.val = []) (hv : v.val = []) :
    check.Side.batch_loop2 B ⟨0#usize, f.small.len⟩ P f.small s ws ss u v ⦃ r => r.1 = P ∧
      Are good el r.2.1.val ((smalls C P f w).flatMap (starLefts C x.points)) ∧
      Are good el r.2.2.val ((smalls C P f w).flatMap (starRights C x.points)) ∧
      r.2.1.val.length = starsTo P f f.small.val.length ∧ r.2.2.val.length = starsTo P f f.small.val.length ⦄ := by
  have hc := cap_eq
  have cs := costs_lt hf h.pack.2.1
  rw [singles_eq h.grouping] at cs
  unfold check.Side.batch_loop2
  refine index_loop _ (fun k (r : alloc.vec.Vec T × alloc.vec.Vec T) =>
    Are good el r.1.val (((List.range k).map (weighed C P f w)).flatMap (starLefts C x.points)) ∧
    Are good el r.2.val (((List.range k).map (weighed C P f w)).flatMap (starRights C x.points)) ∧
    r.1.val.length = starsTo P f k ∧ r.2.val.length = starsTo P f k) _ _ _ _ (by simp)
    ⟨hu ▸ are_nil, hv ▸ are_nil, by simp [hu, starsTo], by simp [hv, starsTo]⟩ ?_ ?_
  · rintro k it it' ⟨a, b⟩ hk ek ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have hk : k.val < f.small.val.length := by simpa using hk
    have hk' : k.val < (order f).length := by rw [order_length]; omega
    have f1 := (small_facts hf h.rings ht hk).1
    have n2 : starsTo P f k.val ≤ starsTo P f f.small.val.length := sum_range_le _ hk.le
    simp only [check.Side.batch_loop2.body, ek, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    refine bind_two (small_line hf k hk) fun L eL => spec_bind (hd.at k hk') fun c ec => spec_bind (hd.from hk' c ec) fun sl hsl => ?_
    subst eL
    refine spec_bind (star_at h hP hs f1 (hf.lines _ (order_mem hk')) sl a b hsl.1.1 hsl.2 (by omega) (by omega)) ?_
    rintro ⟨a', b'⟩ ⟨g1, g2⟩
    rw [hsl.1.2] at g1 g2
    have e1 := g1.are h1
    have e2 := g2.are h2
    have l2 : b'.val.length = starsTo P f (k.val + 1) := by
      rw [e2.length, List.length_append, ← h2.length, h4, star_length h.lanes hs f1, starsTo_succ]
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_, l2⟩
    · rw [List.range_succ, List.map_append, List.flatMap_append, List.map_singleton, List.flatMap_singleton]; exact e1
    · rw [List.range_succ, List.map_append, List.flatMap_append, List.map_singleton, List.flatMap_singleton]; exact e2
    · rw [← l2, e1.length, e2.length, List.length_append, List.length_append, ← h1.length, ← h2.length, h3, h4, stars_length]
  · rintro it it' ⟨a, b⟩ ek h
    simp only [check.Side.batch_loop2.body, ek, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa [smalls] using h⟩

theorem loop3_spec (W : Words64) (h : BigLaws C good el B) (hf : All.FitsAs C P f al) (hs : Stands P s x) (ht : RowsThere P f x)
    (hd : Drawn C good el P f w ws ss) (sums u v : alloc.vec.Vec T) {g} (hg : Tally good el sums.val (1 + f.further.val.length) g)
    {ul vl} (hu : Are good el u.val ul) (hv : Are good el v.val vl) (lu : u.val.length = starsTo P f f.small.val.length)
    (lv : v.val.length = starsTo P f f.small.val.length) :
    check.Side.batch_loop3 B ⟨0#usize, f.whole.len⟩ P f.small f.whole s ws ss sums u v ⦃ r => r.1 = P ∧
      Tally good el r.2.1.val (1 + f.further.val.length) (fun a => g a + ((wholes C P f w).map (linearIn C x a)).sum) ∧
      Are good el r.2.2.1.val (ul ++ (wholes C P f w).flatMap (lefts C x.points)) ∧
      Are good el r.2.2.2.val (vl ++ (wholes C P f w).flatMap (rights C x.points)) ∧
      r.2.2.1.val.length + dotsTo P f f.small.val.length = singles C P f ∧ r.2.2.2.val.length = r.2.2.1.val.length ⦄ := by
  have um := umax W
  have hc := cap_eq
  obtain ⟨-, p0, -, ne⟩ := h.pack
  have cs := costs_lt hf p0
  have ll := hf.places.lengths
  unfold check.Side.batch_loop3
  refine index_loop _ (fun k (r : alloc.vec.Vec T × alloc.vec.Vec T × alloc.vec.Vec T) =>
    let l := (List.range k).map fun k => weighed C P f w (f.small.val.length + k)
    let n := ((List.range k).map fun k => cost C P (order f)[f.small.val.length + k]!).sum + starsTo P f f.small.val.length
    Tally good el r.1.val (1 + f.further.val.length) (fun a => g a + (l.map (linearIn C x a)).sum) ∧
      Are good el r.2.1.val (ul ++ l.flatMap (lefts C x.points)) ∧ Are good el r.2.2.val (vl ++ l.flatMap (rights C x.points)) ∧
      r.2.1.val.length = n ∧ r.2.2.val.length = n)
    _ _ _ _ (by simp) ⟨by simpa using hg, by simpa using hu, by simpa using hv, by simp [lu], by simp [lv]⟩ ?_ ?_
  · rintro k it it' ⟨sm, a, b⟩ hk ek ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    have hk : k.val < f.whole.val.length := by simpa using hk
    have hk' : f.small.val.length + k.val < (order f).length := by rw [order_length]; omega
    have lk := sum_range_le (fun k => cost C P (order f)[f.small.val.length + k]!) (show k.val + 1 ≤ _ from hk)
    have nr : (line P (order f)[f.small.val.length + k.val]!).ring ≠ C.small := by rw [(whole_in hf hk).2]; exact ne.symm
    have tk := takes_whole (hf.lines _ (order_mem hk')) (whole_in hf hk).2 ne
    have := singles_eq (P := P) (f := f) h.grouping
    rw [List.range_succ, List.map_append, List.sum_append] at lk
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at lk
    rw [cost, tk] at lk
    simp only [check.Side.batch_loop3.body, ek, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, lift,
      alloc.vec.Vec.deref_mut]
    step as ⟨c, ec⟩
    have ec' : c.val = f.small.val.length + k.val := by simpa using ec
    refine spec_bind (hd.at c (ec' ▸ hk')) fun i ei => spec_bind (hd.from hk' i (ec' ▸ ei)) fun sl hsl =>
      bind_two (whole_line hf k hk) fun L eL => ?_
    subst eL
    refine spec_bind (add_whole_spec W h.whole hs _ (whole_facts hf ne ht hk) sl _ a b hsl.1
      (takes_whole (hf.lines _ (order_mem hk')) (whole_in hf hk).2 ne ▸ hsl.2) h1 (by omega) h2 h3
      (by omega) (by omega)) ?_
    rintro ⟨r, a', b'⟩ ⟨r1, r2, r3⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [List.range_succ, List.map_append, List.sum_append, List.flatMap_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, add_zero, ← add_assoc, ← List.append_assoc]
    refine ⟨r1, r2, r3, ?_, ?_⟩
    · rw [r2.length, List.length_append, ← h2.length, h4, lefts_length, width, if_neg nr, cost, tk, Nat.add_right_comm]
    · rw [r3.length, List.length_append, ← h3.length, h5, rights_length, width, if_neg nr, cost, tk, Nat.add_right_comm]
  · rintro it it' ⟨sm, a, b⟩ ek k
    simp only [check.Side.batch_loop3.body, ek, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    rw [wholes_eq, singles_eq h.grouping]
    simp only [vec_len_val] at k
    exact ⟨k.1, k.2.1, k.2.2.1, by rw [k.2.2.2.1], k.2.2.2.2.trans k.2.2.2.1.symm⟩

theorem loop4_spec (h : BigLaws C good el B) (hP : All.Base P) (hf : All.FitsAs C P f al) (hs : Stands P s x) (ht : RowsThere P f x)
    (hd : Drawn C good el P f w ws ss) (folded : Bool) (sums u v : alloc.vec.Vec T) {n g ul vl} (hg : Tally good el sums.val (1 + n) g)
    (hu : Are good el u.val ul) (hv : Are good el v.val vl) (lu : u.val.length + dotsTo P f f.small.val.length = singles C P f)
    (lv : v.val.length = u.val.length) :
    check.Side.batch_loop4 B ⟨0#usize, f.small.len⟩ P f.small s ws ss folded sums u v ⦃ r => let l := if folded then smalls C P f w else []
      Tally good el r.1.val (1 + n) (fun a => g a + if 0 = a then (l.map (dotPlain C x)).sum else 0) ∧
      Are good el r.2.1.val (ul ++ l.flatMap (dotLefts C x.points)) ∧ Are good el r.2.2.val (vl ++ l.flatMap (dotRights C x.points)) ∧
      r.2.1.val.length ≤ singles C P f ∧ r.2.1.val.length = r.2.2.val.length ⦄ := by
  have hc := cap_eq
  have cs := costs_lt hf h.pack.2.1
  unfold check.Side.batch_loop4
  refine index_loop _ (fun k (r : Bool × alloc.vec.Vec T × alloc.vec.Vec T × alloc.vec.Vec T) =>
    let l := if folded then (List.range k).map (weighed C P f w) else []
    r.1 = folded ∧ Tally good el r.2.1.val (1 + n) (fun a => g a + if 0 = a then (l.map (dotPlain C x)).sum else 0) ∧
      Are good el r.2.2.1.val (ul ++ l.flatMap (dotLefts C x.points)) ∧ Are good el r.2.2.2.val (vl ++ l.flatMap (dotRights C x.points)) ∧
      r.2.2.1.val.length ≤ u.val.length + dotsTo P f k ∧ r.2.2.1.val.length = r.2.2.2.val.length) _ _ _ _ (by simp)
    ⟨rfl, by simpa using hg, by simpa using hu, by simpa using hv, by simp, lv.symm⟩ ?_ ?_
  · rintro k it it' ⟨fd, sm, a, b⟩ hk ek ⟨rfl, h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    have hk : k.val < f.small.val.length := by simpa using hk
    have hk' : k.val < (order f).length := by rw [order_length]; omega
    obtain ⟨f1, f2, -⟩ := small_facts hf h.rings ht hk
    have n4 := dotsTo_succ (P := P) (f := f) k.val
    have n5 : dotsTo P f (k.val + 1) ≤ dotsTo P f f.small.val.length := sum_range_le _ hk
    simp only [check.Side.batch_loop4.body, ek, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    refine bind_two (small_line hf k hk) fun L eL => ?_
    subst eL
    cases fd
    · exact (spec_ok _).2 ⟨_, rfl, rfl, h1, h2, h3, by dsimp only; omega, h5⟩
    simp only [if_true, List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, List.flatMap_append,
      List.flatMap_singleton, ← List.append_assoc] at h1 h2 h3 ⊢
    cases c : (line P (order f)[k.val]!).dot with
    | none =>
      refine (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
      simp only [dotPlain, dotLefts, dotRights, weighed, c, Option.elim_none, add_zero, Option.toList_none, List.flatMap_nil,
        List.append_nil]
      exact ⟨h1, h2, h3, by omega, h5⟩
    | some d =>
      obtain ⟨k1, t1, t2⟩ := f2.dot d c
      refine spec_bind (spec_mono (alloc.vec.Vec.index_usize_spec sm 0#usize (by have := h1.1; simp; omega)) fun _ e => e ▸ h1.get _) fun t ht =>
        spec_bind (hd.at k hk') fun i ei => spec_bind (hd.from hk' i ei) fun sl hsl => ?_
      refine spec_bind (h.joined P s x hP hs _ d sl a b f1 c k1 t1 t2 hsl.1.1 (by simpa only [takes, c, Option.elim_some] using hsl.2)
        (by omega) (by omega)) ?_
      rintro ⟨y, a', b'⟩ ⟨hy, g1, g2⟩
      rw [hsl.1.2] at hy g1 g2
      have e1 := g1.are h2
      have e2 := g2.are h3
      refine spec_bind (h.whole.plus' ht hy) fun z hz => ?_
      rw [alloc.vec.Vec.index_mut_slice_index]
      refine spec_bind (alloc.vec.Vec.index_mut_usize_spec sm 0#usize (by have := h1.1; simp; omega)) ?_
      rintro ⟨_, back⟩ ⟨-, rfl⟩
      refine (spec_ok _).2 ⟨_, rfl, rfl, ?_, e1, e2, ?_, ?_⟩
      · rw [alloc.vec.Vec.set_val_eq]
        refine (h1.set hz).congr fun j _ => ?_
        simp only [dotPlain, weighed, c, Option.elim_some, show (0#usize).val = 0 from rfl]
        split <;> ring
      · rw [e1.length, List.length_append, ← h2.length, (dot_lengths ..).1]
        rw [Check.joined] at n4; dsimp only; omega
      · rw [e1.length, e2.length, List.length_append, ← h2.length, List.length_append, ← h3.length, h5, (dot_lengths ..).1, (dot_lengths ..).2]
  · rintro it it' ⟨_, sm, a, b⟩ ek ⟨rfl, h⟩
    simp only [check.Side.batch_loop4.body, ek, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa only [smalls, vec_len_val, lu] using h⟩

end Refine.SeedEngine.Batch.Check.Proof
