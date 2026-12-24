import Refine.Yedoma.Proof.Deal.BuildWords
/-! # The inputs, sides and ties of a dealing -/
namespace Refine.Yedoma.Deal
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
open _root_.seed_engine.program (Wire)
variable [X : Engine]

omit X in
theorem mapM_entry {σ α : Type} {all : List α} {l : List ℕ} {m : List α} {s t : σ} (h : l.mapM (entry all) s = some (m, t)) :
    t = s ∧ m.length = l.length ∧ ∀ i (hi : i < l.length), all[l[i]]? = m[i]? := by
  induction l generalizing m with
  | nil => cases h; simp
  | cons a l ih =>
    obtain ⟨b, u, e, m', t', e', h⟩ := run_mapM_cons.1 h
    obtain ⟨ha, e⟩ := run_entry.1 e
    cases e; cases h
    obtain ⟨h1, h2, h3⟩ := ih e'
    refine ⟨h1, by simp [h2], fun i hi => ?_⟩
    cases i with
    | zero => simp [ha]
    | succ i => simpa using h3 i (by simpa using hi)

omit X in
theorem sides_spec (d : deal.Dealing) (i : Usize) (hi : i.val < d.bins.val.length) {m : List Entry}
    (len : m.length = d.bins.val[i.val].entries.val.length)
    (each : ∀ k (hk : k < d.bins.val[i.val].entries.val.length), (d.entries.val.map Entry.of)[d.bins.val[i.val].entries.val[k].val]? = m[k]?) :
    deal.Dealing.sides d i ⦃ v => v.val = m.filterMap (·.side) ⦄ := by
  unfold deal.Dealing.sides deal.Dealing.sides_loop
  step as ⟨b, hb⟩
  subst hb
  refine index_loop _ (fun k x => x.val = (m.take k).filterMap (·.side)) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro k it it' o hk e h1
    have hk : k.val < d.bins.val[i.val].entries.val.length := by simpa using hk
    have hl : o.val.length ≤ k.val := by rw [h1]; exact (List.length_filterMap_le _ _).trans (by simp)
    have := d.bins.val[i.val].entries.property
    have here := each k.val hk
    rw [List.getElem?_eq_getElem (by omega : k.val < m.length), List.getElem?_map, Option.map_eq_some_iff] at here
    obtain ⟨x, hx, here⟩ := here
    obtain ⟨hj, hx⟩ := List.getElem?_eq_some_iff.1 hx
    simp only [deal.Dealing.sides_loop.body, e, bind_tc_ok]
    step as ⟨j, hj'⟩
    subst hj'
    step as ⟨x', hx'⟩
    obtain rfl : x' = x := hx'.trans hx
    rw [List.take_succ_eq_append_getElem (by omega), ← here, List.filterMap_append, ← h1]
    cases s : x'.side with
    | none => exact spec_of_eq rfl ⟨_, rfl, by simp [Entry.of, s]⟩
    | some w =>
      dsimp only
      step as ⟨r, hr⟩
      exact ⟨_, rfl, by simp [Entry.of, s, hr]⟩
  · rintro it it' o e h1
    simp only [deal.Dealing.sides_loop.body, e, bind_tc_ok]
    exact spec_of_eq rfl ⟨_, rfl, by simpa [← len] using h1⟩

theorem open_entry_spec (d : deal.Dealing) (c : gates.Builder) (i r : Usize) (hi : i.val < d.entries.val.length) (hr : 1 ≤ r.val) {y b}
    (run : Dealing.openEntry r.val (Entry.of d.entries.val[i.val]) (.of c) = some (y, b)) :
    deal.Dealing.open_entry d c i r ⦃ d' c' => ∃ x, d' = { d with entries := d.entries.set i x } ∧ Entry.of x = y ∧ Builder.of c' = b ⦄ := by
  unfold deal.Dealing.open_entry
  step as ⟨e, he⟩
  rw [← he] at run
  step as ⟨ring, n, hring, hn⟩
  unfold Dealing.openEntry at run
  cases o : e.owner with
  | Dealer j a f =>
    simp only [Entry.of, o, Owner.of] at run
    rw [run_ite] at run
    dsimp only
    split
    · next late =>
      rw [if_pos late] at run
      obtain ⟨_, t, e1, run⟩ := run_bind.1 run
      obtain ⟨w, t', e2, run⟩ := run_bind.1 run
      cases run
      refine spec_bind (turn_spec c e.slots.2 rfl e1) fun c1 h1 => ?_
      subst h1
      obtain ⟨p, e3, rfl⟩ := on_some e2
      step as ⟨k, hk⟩
      have e4 : X.program_given c1.program ring e.count k 0#u32 = ok (w, p) := by simpa [hring, ← hk] using (answers_some.1 e3).2
      simp only [yedoma.seed_engine.program.Program.given, e4, bind_tc_ok]
      step as ⟨e1, back, he1, hback⟩
      subst hback
      exact ⟨_, rfl, by simp [Entry.of, he1, ← he, o, Owner.of]⟩
    · next early =>
      rw [if_neg early] at run
      cases run
      step as ⟨e1, he1⟩
      step as ⟨e2, back, he2, hback⟩
      subst hback
      exact ⟨_, rfl, by simp [Entry.of, he1, he2, ← he, o, Owner.of]⟩
  | Outside U =>
    simp only [Entry.of, o, Owner.of] at run
    obtain ⟨_, t, e1, run⟩ := run_bind.1 run
    obtain ⟨ws, t', e2, run⟩ := run_bind.1 run
    cases run
    dsimp only
    refine spec_bind (turn_spec c e.slots.1 rfl e1) fun c1 h1 => ?_
    subst h1
    have := width_le e.long
    have := usize_big
    have loop : deal.Dealing.open_entry_loop ⟨0#usize, n⟩ c1 r U e.count (alloc.vec.Vec.with_capacity Wire n) ⦃ c' v =>
        v.val = ws ∧ Builder.of c' = b ⦄ := by
      unfold deal.Dealing.open_entry_loop
      refine map_follows _ _ _ (fun x y t => x.2.val = y ∧ Builder.of x.1 = t) _ _ _ (by simp [hn]) e2 ⟨rfl, rfl⟩ ?_ ?_
      · rintro i it it' ⟨c, out⟩ y t z u hi e hy ⟨rfl, rfl⟩ run
        have hi : i.val < 23 := by simp at hi; omega
        obtain ⟨p, e3, rfl⟩ := on_some run
        simp only [deal.Dealing.open_entry_loop.body, e, bind_tc_ok]
        step as ⟨k, hk⟩
        have e4 := (answers_some.1 e3).2
        simp only [← hk, word_of_val] at e4
        simp only [yedoma.seed_engine.program.Program.of_set, e4, bind_tc_ok]
        step as ⟨o, ho⟩
        exact ⟨_, rfl, ho, rfl⟩
      · rintro it it' ⟨c, out⟩ e h
        simpa [deal.Dealing.open_entry_loop.body, e] using h
    step with loop as ⟨c2, v, hv, hc⟩
    step as ⟨e1, back, he1, hback⟩
    exact ⟨_, by rw [hback], by simp [Entry.of, he1, ← he, o, Owner.of, hv], hc⟩

theorem open_bin_spec (d : deal.Dealing) (c : gates.Builder) (i r : Usize) (hi : i.val < d.bins.val.length) {D : Dealing}
    (hD : D.entries = d.entries.val.map .of) {y b} (run : D.openBin r.val (Bin.of d.bins.val[i.val]) (.of c) = some (y, b)) :
    deal.Dealing.open_bin d c i r ⦃ d' c' => ∃ x, d' = { d with bins := d.bins.set i x } ∧ Bin.of x = y ∧ Builder.of c' = b ⦄ := by
  unfold deal.Dealing.open_bin
  step as ⟨x, hx⟩
  step as ⟨ring, n, hring, hn⟩
  obtain ⟨_, t, e1, run⟩ := run_bind.1 run
  obtain ⟨ws, t1, e2, run⟩ := run_bind.1 run
  obtain ⟨m, t2, e3, run⟩ := run_bind.1 run
  obtain ⟨tie, t3, e4, run⟩ := run_bind.1 run
  obtain ⟨_, t4, e5, run⟩ := run_bind.1 run
  cases run
  obtain ⟨rfl, len, each⟩ := mapM_entry e3
  rw [← hx] at e1 e2 e5
  step with turn_spec c x.slot rfl e1 as ⟨c1, h1⟩
  subst h1
  have := width_le x.long
  have := usize_big
  have loop : deal.Dealing.open_bin_loop ⟨0#usize, n⟩ c1 r x.owner x.count (.new Wire) ⦃ c' v => v.val = ws ∧ Builder.of c' = t2 ⦄ := by
    unfold deal.Dealing.open_bin_loop
    refine map_follows _ _ _ (fun x y t => x.2.val = y ∧ Builder.of x.1 = t) _ _ _ (by simp [hn, Bin.of]) e2 ⟨rfl, rfl⟩ ?_ ?_
    · rintro i it it' ⟨c, out⟩ y t z u hi e hy ⟨rfl, rfl⟩ run
      have hi : i.val < width x.long := by simpa [Bin.of] using hi
      obtain ⟨p, e3, rfl⟩ := on_some run
      have e4 := (answers_some.1 e3).2
      simp only [Bin.of, word_of_val] at e4
      simp only [deal.Dealing.open_bin_loop.body, e, yedoma.seed_engine.program.Program.input, e4, bind_tc_ok]
      step as ⟨o, ho⟩
      exact ⟨_, rfl, ho, rfl⟩
    · rintro it it' ⟨c, out⟩ e h
      simpa [deal.Dealing.open_bin_loop.body, e] using h
  step with loop as ⟨c2, v, hv, hc⟩
  subst hc hv
  step with sides_spec d i hi (m := m) (by simpa [Bin.of, nats] using len)
    (fun k hk => by simpa [Bin.of, nats, hD] using each k (by simpa [Bin.of, nats] using hk)) as ⟨s, hs⟩
  obtain ⟨p, e6, rfl⟩ := on_some e4
  have e7 : X.program_tie_parts c2.program (alloc.vec.Vec.deref s) = ok (tie, p) := by
    have := (answers_some.1 e6).2
    rwa [← hs, ← deref_val s, slice_of_val] at this
  simp only [yedoma.seed_engine.program.Program.tie_parts, e7, bind_tc_ok]
  obtain ⟨p', e8, rfl⟩ := on_some e5
  obtain ⟨fits, e9⟩ := changes_some.1 e8
  step with weighed_spec (alloc.vec.Vec.deref v) (by simpa using fits.2) as ⟨z, hz⟩
  have e10 : X.program_numbers p x.owner (alloc.vec.Vec.deref z) (.Direct tie 1#u32) = ok p' := by
    rw [deref_val] at hz
    rw [← hz, ← deref_val z, slice_of_val] at e9
    simpa [Bin.of] using e9
  simp only [yedoma.seed_engine.program.Program.numbers, e10, bind_tc_ok]
  step as ⟨x1, back, hx1, hback⟩
  subst hback
  exact ⟨_, rfl, by simp [Bin.of, hx1]⟩

omit X in
theorem set_next {α β : Type} (f : α → β) (v : List α) (all y : List β) (x : α) (h : v.map f = y ++ all.drop y.length)
    (hi : y.length < all.length) : (v.set y.length x).map f = (y ++ [f x]) ++ all.drop (y ++ [f x]).length := by
  rw [List.map_set, h, List.set_append_right _ _ le_rfl, List.drop_eq_getElem_cons hi]; simp [-List.getElem_cons_drop]
omit X in
theorem keep_next {β : Type} (all y : List β) (hi : y.length < all.length) :
    y ++ all.drop y.length = (y ++ [all[y.length]]) ++ all.drop (y ++ [all[y.length]]).length := by
  rw [List.drop_eq_getElem_cons hi]; simp
omit X in
theorem at_next {α β : Type} (f : α → β) (v : List α) (all y : List β) (h : v.map f = y ++ all.drop y.length)
    (hi : y.length < all.length) : ∃ h' : y.length < v.length, f v[y.length] = all[y.length] := by
  have len : v.length = all.length := by have := congrArg List.length h; simp at this; omega
  refine ⟨by omega, ?_⟩
  have := congrArg (·[y.length]?) h
  simpa [hi, len] using this

theorem openBin_keeps {D : Dealing} {r x y s t} (run : D.openBin r x s = some (y, t)) : y.count = x.count ∧ y.entries = x.entries := by
  obtain ⟨_, t, e1, run⟩ := run_bind.1 run
  obtain ⟨ws, t1, e2, run⟩ := run_bind.1 run
  obtain ⟨m, t2, e3, run⟩ := run_bind.1 run
  obtain ⟨tie, t3, e4, run⟩ := run_bind.1 run
  obtain ⟨_, t4, e5, run⟩ := run_bind.1 run
  cases run
  exact ⟨rfl, rfl⟩

theorem open_follows {d D} (h : IsDealing d D) (c : gates.Builder) (late : Bool) (r : Usize) :
    Follows (deal.Dealing.open d c late r) (D.open late r.val (.of c)) IsDealing IsBuilder := by
  intro D' b run
  obtain ⟨_, t, e0, run⟩ := run_bind.1 run
  obtain ⟨hr, e0⟩ := run_need.1 e0
  cases e0
  obtain ⟨es, t1, e1, run⟩ := run_bind.1 run
  obtain ⟨bs, t2, e2, run⟩ := run_bind.1 run
  cases run
  have he := h.is.entries
  have hb := h.is.bins
  have first : deal.Dealing.open_loop0 ⟨0#usize, d.entries.len⟩ d c late r ⦃ d' c' =>
      d' = { d with entries := d'.entries } ∧ d'.entries.val.map .of = es ∧ Builder.of c' = t1 ⦄ := by
    unfold deal.Dealing.open_loop0
    refine map_follows _ _ _ (fun x y t => x.1 = { d with entries := x.1.entries } ∧
      x.1.entries.val.map .of = y ++ D.entries.drop y.length ∧ Builder.of x.2 = t) _ _ _ (by simp [he]) e1 ⟨rfl, by simp [he], rfl⟩ ?_ ?_
    · rintro i it it' ⟨d1, c⟩ y t z u hi e hy ⟨h1, h2, rfl⟩ run
      dsimp only at h1 h2 run
      obtain ⟨hi', here⟩ := at_next _ _ _ _ h2 (hy ▸ hi)
      simp only [hy] at hi' here
      simp only [deal.Dealing.open_loop0.body, e, bind_tc_ok]
      step as ⟨x, hx⟩
      rw [← here, ← hx, run_ite] at run
      by_cases go : x.late = late ∧ x.side = none ∧ x.bits.val = []
      · rw [if_pos (by exact go), hx] at run
        refine if_yes go.1 (if_yes (by simp [go.2.1]) ?_)
        step as ⟨b1, hb1⟩
        rw [if_pos (by simp [hb1, go.2.2])]
        step with open_entry_spec d1 c i r hi' hr run as ⟨d2, c2, x', h3, h4, h5⟩
        refine ⟨_, rfl, by rw [h3, h1], ?_, h5⟩
        subst h4
        simpa [h3, hy] using set_next Entry.of _ _ _ x' h2 (hy ▸ hi)
      · rw [if_neg (by exact go)] at run
        cases run
        have same : d1.entries.val.map Entry.of = (y ++ [Entry.of x]) ++ D.entries.drop (y ++ [Entry.of x]).length := by
          rw [h2, keep_next _ _ (hy ▸ hi)]; simp [hy, ← here, hx]
        by_cases a1 : x.late = late
        · by_cases a2 : x.side = none
          · refine if_yes a1 (if_yes (by simp [a2]) ?_)
            step as ⟨b1, hb1⟩
            exact if_no (by rw [hb1]; simpa using fun a3 => go ⟨a1, a2, a3⟩) (spec_of_eq rfl ⟨_, rfl, h1, same, rfl⟩)
          · exact if_yes a1 (if_no (by simpa using a2) (spec_of_eq rfl ⟨_, rfl, h1, same, rfl⟩))
        · exact if_no a1 (spec_of_eq rfl ⟨_, rfl, h1, same, rfl⟩)
    · rintro it it' ⟨d1, c⟩ e ⟨h1, h2, h3⟩
      simp only [deal.Dealing.open_loop0.body, e, bind_tc_ok]
      exact spec_of_eq rfl ⟨_, rfl, h1, by simpa [mapM_length e1] using h2, h3⟩
  unfold deal.Dealing.open
  step with first as ⟨d1, c1, h1, h2, h3⟩
  subst h3
  have bins : d1.bins = d.bins := by rw [h1]
  have kept : bs.length = D.bins.length ∧ ∀ y ∈ bs, y.count < lanes ∧ y.entries.length < lanes := by
    refine ⟨mapM_length e2, ?_⟩
    rw [mapM_as_fold] at e2
    refine foldlM_keeps (fun _ (a : List Bin) _ => ∀ y ∈ a, y.count < lanes ∧ y.entries.length < lanes) e2 nofun ?_
    intro i hi a s a' s' ha e y hy
    obtain ⟨x, _, e, e'⟩ := run_map.1 e
    cases e'
    have old := h.2.2.1.2.2.2 _ (List.getElem_mem hi)
    rcases List.mem_append.1 hy with hy | hy
    · exact ha y hy
    · obtain rfl : y = x := by simpa using hy
      rw [run_ite] at e
      split at e
      · rwa [(openBin_keeps e).1, (openBin_keeps e).2]
      · cases e; exact old
  unfold deal.Dealing.open_loop1
  refine map_follows _ _ _ (fun x y t => x.1 = { d1 with bins := x.1.bins } ∧
    x.1.bins.val.map .of = y ++ D.bins.drop y.length ∧ Builder.of x.2 = t) _ _ _ (by simp [hb, bins]) e2 ⟨rfl, by simp [hb, bins], rfl⟩ ?_ ?_
  · rintro i it it' ⟨d2, c⟩ y t z u hi e hy ⟨h3, h4, rfl⟩ run
    dsimp only at h3 h4 run hi
    obtain ⟨hi', here⟩ := at_next _ _ _ _ h4 (hy ▸ hi)
    simp only [hy] at hi' here
    simp only [deal.Dealing.open_loop1.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    rw [← here, ← hx, run_ite] at run
    by_cases go : x.late = late ∧ x.inputs.val = []
    · rw [if_pos (by exact go), hx] at run
      rw [if_pos go.1]
      step as ⟨x1, hx1⟩
      step as ⟨b1, hb1⟩
      rw [if_pos (by simp [hb1, hx1, ← hx, go.2])]
      step with open_bin_spec d2 c i r hi' (by rw [h3, h2]) run as ⟨d3, c2, x', h5, h6, h7⟩
      refine ⟨_, rfl, by rw [h5, h3], ?_, h7⟩
      subst h6
      simpa [h5, hy] using set_next Bin.of _ _ _ x' h4 (hy ▸ hi)
    · rw [if_neg (by exact go)] at run
      cases run
      have same : d2.bins.val.map Bin.of = (y ++ [Bin.of x]) ++ D.bins.drop (y ++ [Bin.of x]).length := by
        rw [h4, keep_next _ _ (hy ▸ hi)]; simp [hy, ← here, hx]
      split
      · step as ⟨x1, hx1⟩
        step as ⟨b1, hb1⟩
        exact if_no (by rw [hb1, hx1, ← hx]; simpa using fun a3 => go ⟨‹_›, a3⟩) (spec_of_eq rfl ⟨_, rfl, h3, same, rfl⟩)
      · exact spec_of_eq rfl ⟨_, rfl, h3, same, rfl⟩
  · rintro it it' ⟨d2, c⟩ e ⟨h3, h4, h5⟩
    simp only [deal.Dealing.open_loop1.body, e, bind_tc_ok]
    dsimp only at h3 h4
    have h4 : d2.bins.val.map Bin.of = bs := by simpa [kept.1] using h4
    refine spec_of_eq rfl ⟨_, rfl, ⟨by rw [h3, h1]; exact h.1, h.2.1, ⟨h.2.2.1.1, ?_, kept.1 ▸ h.2.2.1.2.2.1, kept.2⟩, ?_⟩, h5⟩
    · exact (mapM_length e1).trans_lt h.2.2.1.2.1
    · rw [h4, show d2.entries = d1.entries by rw [h3], h2, show d2.preparers = d.preparers by rw [h3, h1],
        show d2.turn = d.turn by rw [h3, h1], ← h.is.preparers, ← h.is.turn]

end Refine.Yedoma.Deal
