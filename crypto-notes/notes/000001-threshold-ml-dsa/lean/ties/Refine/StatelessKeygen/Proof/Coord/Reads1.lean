import Refine.StatelessKeygen.Proof.Coord.Shape
import Refine.StatelessKeygen.Proof.Constants
import Refine.StatelessKeygen.Proof.EngineBase
import Refine.StatelessKeygen.Proof.KeyTags
import Refine.StatelessKeygen.Proof.EngineCheckFit
/-! # The coordinator's free functions -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP ControlFlow
open Refine.Stateless (Words64 str8 ascii)
variable [Outside]

/-- A loop on a range whose turns may end it. -/
theorem turns {σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (I : ℕ → σ → Prop) (post : β → Prop)
    (a b : Usize) (s : σ) (hab : a.val ≤ b.val) (h0 : I a.val s)
    (hs : ∀ (i : Usize) it it' s, i.val < b.val → nextOf it = ok (some i, it') → I i.val s → body (it, s) ⦃ r =>
      match r with | .cont x => x.1 = it' ∧ I (i.val + 1) x.2 | .done y => post y ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → I b.val s → body (it, s) ⦃ r =>
      match r with | .cont _ => False | .done y => post y ⦄) : loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine span_loop stepsSize body I post a b s h0 (fun i it it' s _ hi e h => spec_mono (hs i it it' s hi e h) ?_)
    fun it it' s e h => spec_mono (hd it it' s e (by rwa [max_eq_right hab] at h)) ?_
  · rintro (⟨x, y⟩ | y) h
    · exact .inl ⟨y, by rw [show x = it' from h.1], h.2⟩
    · exact .inr ⟨y, rfl, h⟩
  · rintro (x | y) h
    · exact h.elim
    · exact ⟨y, rfl, h⟩
/-- A loop on a range whose turns all return, with nothing to say of its result. -/
theorem returns {σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (a b : Usize) (s : σ) (hab : a.val ≤ b.val)
    (hs : ∀ (i : Usize) it it' s, i.val < b.val → nextOf it = ok (some i, it') → body (it, s) ⦃ r =>
      match r with | .cont x => x.1 = it' | .done _ => True ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) ⦃ r => match r with | .cont _ => False | .done _ => True ⦄) :
    loop body (⟨a, b⟩, s) ⦃ _ => True ⦄ :=
  turns body (fun _ _ => True) _ a b s hab trivial
    (fun i it it' s hi e _ => spec_mono (hs i it it' s hi e) (by rintro (x | y) h; exacts [⟨h, trivial⟩, trivial]))
    fun it it' s e _ => spec_mono (hd it it' s e) (by rintro (x | y) h; exacts [h, trivial])
theorem four_le : (0#usize).val ≤ params.PARTIES.val := by simp [parties]
theorem lt_four {i : Usize} (h : i.val < params.PARTIES.val) : i.val < 4 := parties ▸ h
theorem mem_at {T : Type} {N : Usize} (a : Std.Array T N) (i : ℕ) (h : i < a.val.length) : a.val[i] ∈ a.val := List.getElem_mem h
theorem mem_next {α : Type} {l : List α} {i : ℕ} (h : i < l.length) (x : α) : x ∈ l.take (i + 1) ↔ x ∈ l.take i ∨ x = l[i] := by
  rw [List.take_succ_eq_append_getElem h, List.mem_append, List.mem_singleton]

@[step] theorem member_spec (ws : Slice engine.Window) (j : Usize) :
    member ws j ⦃ r => r = true ↔ ∃ w ∈ ws.val, j.val ∈ nats w.parties.val ⦄ := by
  unfold member member_loop
  refine turns _ (fun k b => b = true ↔ ∃ w ∈ ws.val.take k, j.val ∈ nats w.parties.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' b hi e h
    have hi : i.val < ws.val.length := by simpa using hi
    simp only [member_loop.body, e, bind_tc_ok, mem_next hi]
    step* <;> grind [toWindow]
  · intro it it' b e h
    simpa [member_loop.body, e] using h
@[step] theorem shaped_spec (ws : Slice engine.Window) (j : Usize) (p : Slice (alloc.vec.Vec U32))
    (h : ∀ w ∈ ws.val, w.lo.val ≤ w.hi.val) : shaped ws j p ⦃ r => r = true → Shaped ws.val j.val p.val ⦄ := by
  unfold shaped shaped_loop
  have : loop (fun x : Span × Usize × Bool => shaped_loop.body ws j p x.1 x.2.1 x.2.2) (⟨0#usize, ws.len⟩, 0#usize, true) ⦃ y =>
      y.2 = true → y.1.val ≤ p.val.length ∧ Shaped ws.val j.val (p.val.take y.1.val) ⦄ := by
    refine turns _ (fun k y => y.1.val ≤ k ∧ (y.2 = true → y.1.val ≤ p.val.length ∧
      Shaped (ws.val.take k) j.val (p.val.take y.1.val))) _ _ _ _ (by simp) (by simp [Shaped]) ?_ ?_
    · rintro i it it' ⟨n, b⟩ hi e ⟨h1, h2⟩
      have hi : i.val < ws.val.length := by simpa using hi
      have := h _ (List.getElem_mem hi)
      have := ws.property
      simp only [shaped_loop.body, e, bind_tc_ok, List.take_succ_eq_append_getElem hi]
      step as ⟨w, ew⟩
      step as ⟨m, em⟩
      simp only [toWindow] at em
      subst ew
      split
      · rename_i hm
        split
        · split
          · rename_i hb hn
            have hn : n.val < p.val.length := by simpa using hn
            step*
            refine ⟨by scalar_tac, fun x => ⟨by scalar_tac, ?_⟩⟩
            have := (h2 hb).2
            simp only [Shaped] at this ⊢
            rw [seen1_post, List.take_succ_eq_append_getElem hn, List.map_append, List.filter_append, List.map_append, this]
            simp_all [UScalar.eq_equiv]
          · step*
        · step*
      · rename_i hm
        simp only [spec_ok, true_and]
        refine ⟨by dsimp only at h1 ⊢; omega, fun x => ⟨(h2 x).1, ?_⟩⟩
        have := (h2 x).2
        simp only [Shaped, List.filter_append] at this ⊢
        simp_all
    · rintro it it' ⟨n, b⟩ e h
      simpa [shaped_loop.body, e] using h.2
  step with this as ⟨n, b, hb⟩
  split
  · rename_i t
    simp only [spec_ok, decide_eq_true_eq]
    intro e
    have : n.val = p.val.length := by rw [e]; simp
    simpa [this] using (hb t).2
  · simp
@[step] theorem signers_spec (s : RustSigned) : signers s ⦃ r => r.val ≤ 4 ∧ (0 < r.val → ∃ x, some x ∈ s.val) ⦄ := by
  unfold signers signers_loop
  refine turns _ (fun k n => n.val ≤ k ∧ (0 < n.val → ∃ x, some x ∈ s.val)) _ _ _ _ four_le (by simp) ?_ ?_
  · intro i it it' n hi e h
    have hi := lt_four hi
    simp only [signers_loop.body, e, bind_tc_ok]
    step as ⟨o, eo⟩
    have := mem_at s i.val (by simpa using hi)
    rw [← eo] at this
    step*
    cases o
    · simp at *
    · exact ⟨by scalar_tac, fun _ => ⟨_, this⟩⟩
  · intro it it' n e h
    simpa [signers_loop.body, e, parties] using h
@[step] theorem first_signatures_spec (s : RustSigned) (n : Usize) (h : GoodSigned s) :
    first_signatures s n ⦃ r => (toSigs r).Fits ⦄ := by
  unfold first_signatures first_signatures_loop
  refine turns _ (fun k v => v.val.length ≤ k ∧ ∀ x ∈ v.val, x.1.val < 4 ∧ x.2.val.length = 3309) _ _ _ _ four_le (by simp) ?_ ?_
  · intro i it it' v hi e hv
    have hi := lt_four hi
    have := usize_big
    simp only [first_signatures_loop.body, e, bind_tc_ok]
    step as ⟨o, eo⟩
    have := h _ (mem_at s i.val (by simpa using hi))
    rw [← eo] at this
    cases o <;> step*
    simp_all; grind
  · intro it it' v e hv
    simp only [first_signatures_loop.body, e, bind_tc_ok]
    step*
    simp only [toSigs, Sigs.Fits, List.length_map, List.forall_mem_map, bytes_length]
    exact ⟨parties ▸ hv.1, hv.2⟩
@[step] theorem values_of_spec (v : RustVectors) (h : GoodVectors v) :
    values_of v ⦃ r => ∀ x, some x ∈ r.val → GoodVector x ⦄ := by
  unfold values_of values_of_loop
  refine turns _ (fun _ r => ∀ x, some x ∈ r.val → GoodVector x) _ _ _ _ four_le (by simp [Array.make]) ?_ ?_
  · intro i it it' r hi e hr
    have hi := lt_four hi
    simp only [values_of_loop.body, e, bind_tc_ok]
    step as ⟨o, eo⟩
    have := h _ (mem_at v i.val (by simpa using hi))
    rw [← eo] at this
    rcases o with _ | ⟨a, b⟩ <;> step*
    intro x hx
    simp_all
    rcases List.mem_or_eq_of_mem_set hx with hx | hx
    exacts [hr _ hx, by cases hx; exact this _ _ eo.symm]
  · intro it it' v e hv
    simpa [values_of_loop.body, e] using hv
@[step] theorem given_fits_spec (g : keygen.wire.Given) (j : Usize) : given_fits g j ⦃ _ => True ⦄ := by
  unfold given_fits
  have := usize_big
  step as ⟨n, hn⟩
  have : n.val ≤ 76032 := by rw [hn]; split <;> simp
  simp only [tag_eq]
  step*
theorem slots : SLOTS = 16#usize := by unfold SLOTS; rfl
@[step] theorem slot_spec (a : Ask) (h : GoodAsk a) : slot a ⦃ r => r.val < 16 ⦄ := by
  unfold slot
  cases a <;> simp only [slots, GoodAsk] at h ⊢ <;> step*
@[step] theorem rests_on_spec (a : Ask) : rests_on a ⦃ r => r.val ≤ 6 ⦄ := by
  unfold rests_on
  cases a <;> simp
@[step] theorem second_pass_spec (a : Ask) (r) : second_pass a r ⦃ _ => True ⦄ := by
  unfold second_pass
  cases a <;> simp only [spec_ok] <;> (repeat' split) <;> simp
@[step] theorem of_products_spec (a : Ask) : of_products a ⦃ _ => True ⦄ := by
  unfold of_products
  cases a <;> simp
@[step] theorem outlasts_spec (a b) (x : Bool) : lists.outlasts a b x ⦃ _ => True ⦄ := by
  unfold lists.outlasts
  simp only [arrays_eq, bind_tc_ok]
  step*

@[step] theorem cut_spec (parties : Std.Array Bool 4#usize) (segment : Usize) (h : segment.val < 2) :
    cut parties segment ⦃ r => Cut r.val ⦄ := by
  unfold cut cut_loop0 cut_loop1
  have := usize_big
  have a : loop (fun x : Span × alloc.vec.Vec Usize => cut_loop0.body parties x.1 x.2)
      (⟨0#usize, params.PARTIES⟩, alloc.vec.Vec.new Usize) ⦃ v => (∀ i ∈ v.val, i.val < 4) ∧ v.val.Nodup ⦄ := by
    refine turns _ (fun k v => v.val.length ≤ k ∧ (∀ i ∈ v.val, i.val < k) ∧ v.val.Nodup) _ _ _ _ four_le (by simp) ?_ ?_
    · intro i it it' v hi e hv
      have hi := lt_four hi
      simp only [cut_loop0.body, e, bind_tc_ok]
      step*
      rw [active1_post]
      refine ⟨by simp; omega, by grind, List.nodup_append.2 ⟨hv.2.2, by simp, ?_⟩⟩
      intro x hx y hy e
      have := hv.2.1 x hx
      simp at hy; subst e hy; omega
    · intro it it' v e hv
      simp only [cut_loop0.body, e, bind_tc_ok]
      step*
      exact ⟨StatelessKeygen.parties ▸ hv.2.1, hv.2.2⟩
  step with a as ⟨v, h4, hn⟩
  step as ⟨s, es⟩
  step with windows_for_spec v.deref s (by simp [es, Array.make, nats]) (by simpa using h4) (by simpa using hn) as ⟨w, hl, hg, hf, _⟩
  refine turns _ (fun _ u => u.val.length = w.val.length ∧ Cut u.val) _ _ _ _ (by simp)
    ⟨rfl, hl, fun x hx => ⟨hg.2 x hx, (hf.1 _ (List.mem_map_of_mem hx)).2.2⟩⟩ ?_ ?_
  · intro i it it' u hi e hu
    have hi : i.val < u.val.length := by simpa [hu.1] using hi
    simp only [cut_loop1.body, e, bind_tc_ok]
    step as ⟨x, back, ex, eb⟩
    have := hu.2.2 _ (List.getElem_mem hi)
    refine ⟨by simp [eb, hu.1], by simpa [eb] using hu.2.1, fun y hy => ?_⟩
    simp only [eb, alloc.vec.Vec.set_val_eq] at hy
    rcases List.mem_or_eq_of_mem_set hy with hy | rfl
    · exact hu.2.2 y hy
    · rw [ex]
      exact ⟨⟨this.1.1, by simp [toWindow]; omega, this.1.2.2⟩, this.2⟩
  · intro it it' u e hu
    simpa [cut_loop1.body, e] using hu.2

/-- The number of the first k windows that hold j. -/
def before (ws : List engine.Window) (k j : ℕ) : ℕ := ((ws.take k).filter (j ∈ nats ·.parties.val)).length
theorem shaped_at {ws : List engine.Window} {k j : ℕ} {p : List (alloc.vec.Vec U32)} (h : Shaped ws j p) (hk : k < ws.length)
    (hj : j ∈ nats ws[k].parties.val) : ∃ x, p[before ws k j]? = some x ∧ x.val.length = ws[k].hi.val - ws[k].lo.val := by
  have e : ws.filter (j ∈ nats ·.parties.val) = (ws.take k).filter (j ∈ nats ·.parties.val) ++
      ws[k] :: (ws.drop (k + 1)).filter (j ∈ nats ·.parties.val) := by
    conv_lhs => rw [← List.take_append_drop k ws, List.drop_eq_getElem_cons hk]
    simp only [List.filter_append, List.filter_cons, hj, decide_true, if_true]
  have := congrArg (·[before ws k j]?) h
  simp only [Shaped, e, before, List.map_append, List.getElem?_map] at this
  rw [List.getElem?_append_right (by simp)] at this
  simpa [before] using this
theorem open_one_spec (w : engine.Window) (p : Std.Array (Option (alloc.vec.Vec (alloc.vec.Vec U32))) 4#usize) (at' : Std.Array Usize 4#usize)
    (hw : (toWindow w).Fits) (hp : ∀ j ∈ w.parties.val, ∀ x ∈ p.val[j.val]!, ∃ y, x.val[(at'.val[j.val]!).val]? = some y ∧
      Low y.val ∧ y.val.length = w.hi.val - w.lo.val) :
    open_one w p at' ⦃ r => Low r.val ∧ r.val.length = w.hi.val - w.lo.val ⦄ := by
  have h4 : ∀ j ∈ w.parties.val, j.val < 4 := fun j hj => hw.1.2.2 _ (List.mem_map_of_mem hj)
  have lo : w.lo.val < w.hi.val := hw.1.1
  have zero : (do let i ← w.hi - w.lo; alloc.vec.from_elem core.clone.CloneU32 0#u32 i) ⦃ r =>
      Low r.val ∧ r.val.length = w.hi.val - w.lo.val ⦄ := by
    step*
    simp_all [Low, q]
  have one (j : Usize) (hj : j ∈ w.parties.val) (x) (hx : p.val[j.val]! = some x) {β : Type} (f : Slice U32 → Result β) (post : β → Prop)
      (hf : ∀ s, Low s.val → s.val.length = w.hi.val - w.lo.val → f s ⦃ post ⦄) : (do
        let i ← Array.index_usize at' j
        let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U32)) x i
        let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U32) v ()
        f s) ⦃ post ⦄ := by
    obtain ⟨y, e, l, n⟩ := hp j hj x hx
    have := h4 j hj
    step as ⟨i, ei⟩
    rw [getElem!_pos at'.val _ (by simpa using this), ← ei] at e
    obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 e
    step as ⟨v, ev⟩
    step with Check.whole_vec v as ⟨s, es⟩
    exact hf s (by rw [es, ev, e]; exact l) (by rw [es, ev, e]; exact n)
  unfold open_one
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  step as ⟨d, ed⟩
  have ha : a ∈ w.parties.val := ea ▸ List.getElem_mem _
  have hb : b ∈ w.parties.val := eb ▸ List.getElem_mem _
  have hd : d ∈ w.parties.val := ed ▸ List.getElem_mem _
  have := h4 a ha; have := h4 b hb; have := h4 d hd
  step as ⟨x, ex⟩
  step as ⟨y, ey⟩
  step as ⟨z, ez⟩
  cases x; · exact zero
  cases y; · exact zero
  cases z; · exact zero
  refine one a ha _ (by rw [getElem!_pos p.val _ (by simpa), ex]) _ _ fun s ls ns => ?_
  refine one b hb _ (by rw [getElem!_pos p.val _ (by simpa), ey]) _ _ fun t lt nt => ?_
  refine one d hd _ (by rw [getElem!_pos p.val _ (by simpa), ez]) _ _ fun u lu nu => ?_
  refine spec_mono (open_window_spec w _ s t u (by simp [Array.make]) h4 ls lt lu) fun r hr => ⟨hr.1, by rw [hr.2]; omega⟩
theorem seen_spec (seen : Std.Array Usize 4#usize) (a : Std.Array Usize 3#usize) (ha : ∀ j ∈ a.val, j.val < 4)
    (hn : (nats a.val).Nodup) (hs : ∀ j < 4, (seen.val[j]!).val ≤ 4) :
    open_all_loop0_loop0 ⟨0#usize, 3#usize⟩ seen a ⦃ r =>
      ∀ j < 4, (r.val[j]!).val = (seen.val[j]!).val + if j ∈ nats a.val then 1 else 0 ⦄ := by
  unfold open_all_loop0_loop0
  have := usize_big
  refine turns _ (fun k r => ∀ j < 4, (r.val[j]!).val = (seen.val[j]!).val + if j ∈ nats (a.val.take k) then 1 else 0)
    _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · intro k it it' r hi e hr
    have hi : k.val < a.val.length := by simpa using hi
    have h4 := ha _ (List.getElem_mem hi)
    have new : a.val[k.val].val ∉ nats (a.val.take k.val) := by
      rw [← List.take_append_drop k.val a.val, List.drop_eq_getElem_cons hi, nats_append] at hn
      exact fun x => List.disjoint_of_nodup_append hn x (List.mem_map_of_mem List.mem_cons_self)
    have h1 := hr _ h4
    have := hs _ h4
    rw [getElem!_pos r.val _ (by simpa using h4), if_neg new] at h1
    simp only [open_all_loop0_loop0.body, e, bind_tc_ok]
    step*
    intro j hj
    rw [List.take_succ_eq_append_getElem hi, nats_append]
    have := hr j hj
    by_cases x : j = a.val[k.val].val
    · subst x; simp_all [nats]
    · simp_all [nats, List.getElem_set_ne (Ne.symm x)]
  · intro it it' r e hr
    simp only [open_all_loop0_loop0.body, e, bind_tc_ok]
    step*
    simpa [List.take_of_length_le] using hr
@[step] theorem open_all_spec (ws : Slice engine.Window) (p : Std.Array (Option (alloc.vec.Vec (alloc.vec.Vec U32))) 4#usize)
    (hc : Cut ws.val) (hp : ∀ j < 4, ∀ x ∈ p.val[j]!, GoodPoints x.val ∧ Shaped ws.val j x.val) :
    open_all ws p ⦃ r => GoodVector r ⦄ := by
  unfold open_all open_all_loop0
  step as ⟨out, eo⟩
  refine turns _ (fun k (y : alloc.vec.Vec U32 × Std.Array Usize 4#usize) => Low y.1.val ∧ y.1.val.length = 5635 ∧
    ∀ j < 4, (y.2.val[j]!).val = before ws.val k j) _ _ _ _ (by simp) ⟨fun x hx => by rw [eo] at hx; rw [List.eq_of_mem_replicate hx]; simp [q], by rw [eo, List.length_replicate]; simp, fun j hj => by
      interval_cases j <;> simp [before]⟩ ?_ ?_
  · rintro i it it' ⟨o, seen⟩ hi e ⟨lo, ln, hs⟩
    have hi : i.val < ws.val.length := by simpa using hi
    obtain ⟨fits, top⟩ := hc.2 _ (List.getElem_mem hi)
    have lt : ws.val[i.val].lo.val < ws.val[i.val].hi.val := fits.1.1
    have h4 : ∀ j ∈ ws.val[i.val].parties.val, j.val < 4 := fun j hj => fits.1.2.2 _ (List.mem_map_of_mem hj)
    dsimp only at lo ln hs
    simp only [open_all_loop0.body, e, bind_tc_ok]
    step as ⟨w, ew⟩
    subst ew
    step as ⟨s, back, es, eb, ek⟩
    step with open_one_spec _ p seen fits (fun j hj x hx => by
      obtain ⟨g, sh⟩ := hp _ (h4 j hj) x hx
      obtain ⟨y, e, n⟩ := shaped_at sh hi (List.mem_map_of_mem hj)
      exact ⟨y, by rw [hs _ (h4 j hj)]; exact e, (g.2 y (List.mem_of_getElem? e)).1, n⟩) as ⟨v, lv, nv⟩
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simpa [eb] using nv.symm)) fun t et => ?_
    step with seen_spec seen _ h4 fits.1.2.1 (fun j hj => by
      rw [hs j hj]; exact (List.length_filter_le ..).trans (by have := hc.1; simp; omega)) as ⟨seen', hs'⟩
    have ev : (back t).val = o.val.setSlice! ws.val[i.val].lo.val v.val := by
      simp [ek, et, alloc.vec.Vec.setSlice!]; rfl
    refine ⟨fun x hx => ?_, by simp [ev, ln], fun j hj => ?_⟩
    · simp only [ev, List.setSlice!, List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      exacts [lo _ (List.mem_of_mem_take hx), lv _ (List.mem_of_mem_take hx), lo _ (List.mem_of_mem_drop hx)]
    · rw [hs' j hj, hs j hj, before, before, List.take_succ_eq_append_getElem hi, List.filter_append, List.length_append]
      split <;> simp [*]
  · rintro it it' ⟨o, seen⟩ e h
    simp only [open_all_loop0.body, e, bind_tc_ok]
    step*
    exact ⟨h.1, by rw [h.2.1]; norm_num⟩

end Refine.StatelessKeygen.Coord
