import Refine.Yedoma.Proof.Layout.PureWords
/-! # The calls of the layout on lists of lanes -/
namespace Refine.Yedoma.Pure
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust yedoma Classical
open Refine.SeedEngine (Words64)
open Deal (Pool Lines pairs)
open profile (Kind)
variable {p : profile.Profile} {o : items.Order}

@[step] theorem places_of_spec (sorts : Slice layout.Sort) (parts : Slice (Usize × Usize)) (h : parts.val.length ≤ 1024)
    (hs : ∀ x ∈ parts.val, x.1.val < sorts.val.length) :
    layout.places_of sorts parts ⦃ r => r.val = placesOf (sorts.val.map .of) (pairs parts.val) ∧ r.val ≤ 1536 * parts.val.length ⦄ := by
  have := usize_big
  unfold layout.places_of layout.places_of_loop
  refine index_loop (fun x => layout.places_of_loop.body sorts parts x.1 x.2)
    (fun k (r : Usize) => r.val = placesOf (sorts.val.map .of) ((pairs parts.val).take k) ∧ r.val ≤ 1536 * k) _ 0#usize _ _ (by simp)
    (by simp [placesOf]) ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi' : i.val < parts.val.length := by simpa using hi
    simp only [layout.places_of_loop.body, e, bind_tc_ok]
    step as ⟨a, b, ea⟩
    have := hs _ (List.getElem_mem hi')
    have hb : a.val < sorts.val.length := by rw [← ea] at this; exact this
    step as ⟨s, es⟩
    step with shape_words as ⟨z, _, ez⟩
    have := shape_le s.kind
    step as ⟨y, ey⟩
    refine ⟨y, rfl, ?_, by omega⟩
    rw [List.take_add_one, ey, h1]
    simp [placesOf, pairs, hi', ← ea, hb, ez, es, Lot.size, Lot.of]
  · rintro it it' r e ⟨h1, h2⟩
    simp only [layout.places_of_loop.body, e, bind_tc_ok]
    exact ⟨r, rfl, by rw [h1, List.take_of_length_le (by simp [pairs])], by simpa using h2⟩
@[step] theorem entries_of_spec (l : deal.Lines) (k : Usize) (h : ∀ w ∈ (Lines.of l).words, k.val < w.length) :
    layout.entries_of l k ⦃ r => nats r.val = (Lines.of l).words.map (·[k.val]!.1) ⦄ := by
  unfold layout.entries_of layout.entries_of_loop
  refine spec_mono (push_loop (fun x => layout.entries_of_loop.body l.words k x.1 x.2) (·.val)
    (fun w => ((Lines.of l).words[w]!)[k.val]!.1) _ ?_ ?_) fun r e => ?_
  · intro i it it' x hi e hx
    have hi' : i.val < l.words.val.length := by simpa using hi
    simp only [layout.entries_of_loop.body, e, bind_tc_ok]
    step as ⟨v, ev⟩
    have hk : k.val < v.val.length := by simpa [ev] using h _ (List.mem_map_of_mem (List.getElem_mem hi'))
    step as ⟨a, b, c, ea⟩
    step as ⟨y, ey⟩
    refine ⟨a, y, rfl, ey, ?_⟩
    simp [Lines.of, hi', ← ev, hk, ← ea]
  · intro it it' x e; simp [layout.entries_of_loop.body, e]
  · rw [nats, e]; apply List.ext_getElem <;> simp [Lines.of]
    intro i h; simp [h, List.getElem?_map]
@[step] theorem by_top_spec (hp : (Profile.of p).Valid) (count : Usize) (h : count.val ≤ 64) :
    layout.by_top p count ⦃ r => pairs r.val = byTop (.of p) count.val ⦄ := by
  have := usize_big
  have hs := slots_le hp
  have := low_val
  unfold layout.by_top layout.by_top_loop
  have : p.slots.val * count.val ≤ 11 * 64 := Nat.mul_le_mul hs.2 h
  step as ⟨n, hn⟩
  refine spec_mono (push_loop (fun x => layout.by_top_loop.body _ _ _ _ _ _ _ _ _ _ count x.1 x.2) (fun x => (x.1.val, x.2.val))
    (fun i => (i % count.val * 1536 + ((Profile.of p).top (i / count.val)).1, ((Profile.of p).top (i / count.val)).2)) _ ?_ ?_) fun r e => ?_
  · intro i it it' x hi e hx
    have hc : 0 < count.val := Nat.pos_of_ne_zero fun z => by simp [hn, z] at hi
    simp only [layout.by_top_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    have hj' : j.val < p.slots.val := by rw [hj, Nat.div_lt_iff_lt_mul hc]; omega
    step with top_spec p hp j hj' as ⟨f, l, e1⟩
    have ht := (top_le (P := .of p) hs hj').1
    rw [← e1] at ht
    have := Nat.mod_lt i.val hc
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc'⟩
    step as ⟨y, ey⟩
    exact ⟨_, y, rfl, ey, by rw [← hj, ← e1, hc', hb, ha, low_val]; exact ⟨rfl, rfl⟩⟩
  · intro it it' x e; simp [layout.by_top_loop.body, e]
  · rw [pairs, e, hn]; rfl
@[step] theorem top_runs_spec (hp : (Profile.of p).Valid) (count n : Usize) (h : count.val ≤ 64) :
    layout.top_runs p count n ⦃ r => pairs r.val = topRuns (.of p) count.val n.val ⦄ := by
  have := usize_big
  have hs := slots_le hp
  have := low_val
  unfold layout.top_runs layout.top_runs_loop
  have key := push_loop (fun x => layout.top_runs_loop.body p.n p.f p.m p.t p.approvers p.slots p.fixed p.flat p.approval p.seals count x.1 x.2)
    (fun x => (x.1.val, x.2.val)) (fun s => (count.val * ((Profile.of p).top s).1, count.val * ((Profile.of p).top s).2)) p.slots
    (fun i it it' x hi e hx => by
      simp only [layout.top_runs_loop.body, e, bind_tc_ok]
      step with top_spec p hp i hi as ⟨f, l, e1⟩
      have ht := (top_le (P := .of p) hs hi).1
      rw [← e1] at ht
      have : count.val * f.val ≤ 64 * 1536 := Nat.mul_le_mul h (by simp at ht; omega)
      have : count.val * l.val ≤ 64 * 1536 := Nat.mul_le_mul h (by simp at ht; omega)
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨y, ey⟩
      exact ⟨_, y, rfl, ey, by rw [← e1, ha, hb]; exact ⟨rfl, rfl⟩⟩)
    (fun it it' x e => by simp [layout.top_runs_loop.body, e])
  step with key as ⟨out, e⟩
  have hl : out.val.length = p.slots.val := by simpa using congrArg List.length e
  step as ⟨a, ha⟩
  rw [low_val] at ha
  split
  · step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨y, ey⟩
    have : count.val * 1536 < n.val := by scalar_tac
    simp only [topRuns, pairs, ey, List.map_append, e, this, if_true]
    simp [hd, hc, hb, low_val]; rfl
  · have : ¬ count.val * 1536 < n.val := by scalar_tac
    simp only [spec_ok, topRuns, pairs, e, this, if_false, List.append_nil]; rfl
@[step] theorem column_spec (payloads : Slice (alloc.vec.Vec seed_engine.program.Wire)) (i : Usize)
    (h : ∀ x ∈ payloads.val, i.val < x.val.length) : layout.column payloads i ⦃ r => r.val = (columnsOf payloads.val).map (·[i.val]!) ⦄ := by
  unfold layout.column layout.column_loop
  refine spec_mono (push_loop (fun x => layout.column_loop.body payloads i x.1 x.2) id
    (fun g => ((columnsOf payloads.val)[g]!)[i.val]!) _ ?_ ?_) fun r e => ?_
  · intro g it it' x hi e hx
    have hi' : g.val < payloads.val.length := by simpa using hi
    simp only [layout.column_loop.body, e, bind_tc_ok]
    step as ⟨v, ev⟩
    have hk : i.val < v.val.length := ev ▸ h _ (List.getElem_mem hi')
    step as ⟨a, ea⟩
    step as ⟨y, ey⟩
    exact ⟨a, y, rfl, ey, by simp [columnsOf, hi', ← ev, hk, ea]⟩
  · intro it it' x e; simp [layout.column_loop.body, e]
  · rw [List.map_id] at e; rw [e]; apply List.ext_getElem <;> simp [columnsOf]; intro i h; simp [h]
@[step] theorem served_spec (m : Slice U32) (lines : Usize) (hm : m.val.length < lanes) (h : ∀ i ∈ m.val, i.val < lines.val) :
    layout.served m lines ⦃ r => nats r.val = served (nats m.val) lines.val ⦄ := by
  have hN : seed_engine.program.NONE.val = noLane := by simp [seed_engine.program.NONE, noLane, U32.rMax]
  unfold layout.served layout.served_loop
  step as ⟨out, e0⟩
  refine index_loop (fun x => layout.served_loop.body m x.1 x.2) (fun k (r : alloc.vec.Vec U32) => r.val.length = lines.val ∧
    nats r.val = ((nats m.val).zipIdx.take k).foldl (fun out x => out.set x.1 x.2) (.replicate lines.val noLane)) _ 0#usize _ _ (by simp)
    ⟨by simp [e0], by simp [e0, nats, hN]⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi' : i.val < m.val.length := by simpa using hi
    simp only [layout.served_loop.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    have := h _ (List.getElem_mem hi')
    have hc : (UScalar.cast .Usize a).val = a.val := by simp
    have hd : (UScalar.cast .U32 i).val = i.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [lanes] at hm; simp; omega)
    simp only [lift, bind_tc_ok]
    step as ⟨b, back, eb, eback⟩
    refine ⟨_, rfl, by simp [eback, h1], ?_⟩
    rw [List.take_add_one, List.foldl_append, ← h2]
    simp [eback, nats, hi', List.map_set, hd, ea]
  · rintro it it' r e ⟨h1, h2⟩
    simp only [layout.served_loop.body, e, bind_tc_ok]
    exact ⟨r, rfl, by rw [h2, List.take_of_length_le (by simp)]; rfl⟩
@[step] theorem sorted_lanes_spec (hp : (Profile.of p).Valid) (count : Usize) (h : count.val ≤ 64) :
    layout.sorted_lanes p count ⦃ r => nats r.val = sortedLanes (.of p) count.val ⦄ := by
  have := usize_big
  have := low_val
  unfold layout.sorted_lanes layout.sorted_lanes_loop
  step with Proof.shapes .Low as ⟨sh, es, hlane⟩
  step as ⟨n, hn⟩
  step as ⟨out, e0⟩
  step as ⟨n', hn'⟩
  rw [low_val] at hn hn'
  refine spec_mono (fold_loop (fun x => layout.sorted_lanes_loop.body p count sh x.1 x.2) (fun r => nats r.val)
    (fun out i => out.set ((shape .Low).lane count.val (i % 1536) (i / 1536)) (rounded (.of p) count.val (i / 1536) (i % 1536)))
    (fun _ r => r.val.length = count.val * 1536) 0#usize n' out (by simp) (by simp [e0, hn]) ?_ ?_) fun r e => ?_
  · intro i it it' x _ hi e hx
    simp only [layout.sorted_lanes_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    rw [low_val] at ha hb
    have ha' : a.val < count.val := by omega
    have hb' : b.val < 1536 := by omega
    step as ⟨c, hc, hc'⟩
    step with hlane count b a (by omega) hb' ha' as ⟨d, hd⟩
    have hlt : d.val < count.val * 1536 := by
      have := Proof.position_lt .Low (b.val / 8) (by show _ < 192; omega)
      have h2 : b.val % 8 * (shape .Low).blocks + (shape .Low).position (b.val / 8) + 1 ≤ 1536 := by
        have hB : (shape .Low).blocks = 192 := rfl
        rw [hB] at this ⊢; omega
      have := Nat.mul_le_mul_right count.val h2
      rw [hd, Shape.lane]; nlinarith
    step as ⟨y, back, ey, eback⟩
    have hz : (UScalar.cast .U32 c).val = c.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    simp only [lift, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simp [eback, nats, List.map_set, hz, hd, hc, ha, hb], by simp [eback, hx]⟩
  · intro it it' x e; simp [layout.sorted_lanes_loop.body, e]
  · rw [e.1, sortedLanes, List.range_eq_range', hn']; simp [e0, nats, hn]
@[step] theorem names_new_spec (o : items.Order) : layout.names_new o ⦃ b => (b = true ↔ NamesNew (.of o)) ⦄ := by
  unfold layout.names_new layout.names_new_loop
  refine index_loop (fun x => layout.names_new_loop.body o.attempts x.1 x.2) (fun k (b : Bool) => b = true ↔
    ∃ a ∈ (Order.of o).attempts.take k, carries a.1 + carries a.2 < 2) _ 0#usize _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e h
    have hi' : i.val < o.attempts.val.length := by simpa using hi
    have := usize_big
    simp only [layout.names_new_loop.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    step as ⟨k, ek⟩
    step as ⟨f, ef⟩
    step as ⟨x, ex⟩
    step as ⟨y, ey⟩
    have : x.val ≤ 1 := by rw [ex]; cases Named.of k <;> simp [carries]
    have : y.val ≤ 1 := by rw [ey]; cases Named.of f <;> simp [carries]
    step as ⟨z, ez⟩
    refine ⟨_, rfl, ?_⟩
    have h0 : (Order.of o).attempts[i.val]? = some (.of k, .of f) := by simp [Order.of, hi', ← ea, ek, ef]
    rw [List.take_add_one, h0]
    simp only [Bool.or_eq_true, h, decide_eq_true_eq, Option.toList_some, List.mem_append, List.mem_singleton, or_and_right, exists_or,
      exists_eq_left, ← ex, ← ey, ← ez]
    exact or_congr_right (by scalar_tac)
  · intro it it' r e h
    simp only [layout.names_new_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨r, rfl, h.trans ?_⟩
    rw [List.take_of_length_le (by simp [Order.of])]
    simp only [NamesNew, Order.named, List.mem_flatMap]
    constructor
    · rintro ⟨⟨a, b⟩, m, h⟩
      cases a
      · exact ⟨_, ⟨_, m, List.mem_cons_self⟩, _, rfl⟩
      · cases b
        · exact ⟨_, ⟨_, m, List.mem_cons_of_mem _ List.mem_cons_self⟩, _, rfl⟩
        · simp [carries] at h
    · rintro ⟨x, ⟨⟨a, b⟩, m, h⟩, i, e⟩
      refine ⟨_, m, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp only at e <;> subst e
      · cases b <;> simp [carries]
      · cases a <;> simp [carries]

end Refine.Yedoma.Pure
