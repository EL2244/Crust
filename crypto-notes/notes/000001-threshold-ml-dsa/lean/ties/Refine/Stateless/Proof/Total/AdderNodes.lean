import Refine.Stateless.Proof.Total.AdderSay
/-! # The work of one node -/
noncomputable section
namespace Refine.Stateless.Total
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust nunatak_stateless
open Refine.Nunatak (vec_read slice_read vec_write set_at zeros clone32 clone64)

variable {D : PD}
theorem pairs_len (l : List (Usize × Bool)) : (pairs l).length = l.length := by simp [pairs]

theorem pending_masks_spec (a : adder.Adder) {m c L : ℕ} (h : Pending (still a) m c L) (hc : c < 2 ^ 10) :
    adder.Adder.pending_masks a ⦃ r => r.val.length = c ∧ Under m r.val ⦄ := by
  have lp : a.pending.val.length = c := h.1
  unfold adder.Adder.pending_masks adder.Adder.pending_masks_loop
  refine index_loop _ (fun i (r : alloc.vec.Vec Usize) => r.val.length = i ∧ Under m r.val) _ _ _ _ (by simp)
    ⟨by simp [alloc.vec.Vec.with_capacity], by simpa [alloc.vec.Vec.with_capacity] using Under.nil⟩ ?_ ?_
  · rintro i it it' r hi e ⟨lr, hr⟩
    have hi : i.val < a.pending.val.length := by simpa using hi
    simp only [adder.Adder.pending_masks_loop.body, e, bind_tc_ok]
    step with vec_at a.pending i hi as ⟨x, k, u, hk⟩
    step with push_to r k (by omega) as ⟨r', er⟩
    exact ⟨_, rfl, by simp [er, lr], er ▸ hr.concat (h.2 _ hk).1⟩
  · rintro it it' r e ⟨lr, hr⟩
    simp only [adder.Adder.pending_masks_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [lp] using lr, hr⟩

/-- The test of a pick, read on the entry (x, b). -/
theorem sel_cases (i x : Usize) (b : Bool) {β : Type} (yes no : Result β) :
    (if x = i then (if b then (if x > i then (if b then yes else no) else no) else yes)
      else if x > i then (if b then yes else no) else no) = if PD.sel i.val (x.val, b) then yes else no := by
  by_cases e : x = i
  · subst e; cases b <;> simp [PD.sel]
  · have : x.val ≠ i.val := fun k => e (UScalar.eq_of_val_eq k)
    by_cases c : i.val < x.val <;> cases b <;> simp [PD.sel, e, this, c]
theorem index_eq {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok v.val[i.val] := by
  obtain ⟨x, e, h⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i h)
  rw [alloc.vec.Vec.index_slice_index, e, h]

theorem product_lists_spec (a : adder.Adder) (h : PlanIs a.plan D) (g : D.Good) (k : Usize) (hk : k.val < D.nn) {m : ℕ}
    (ms : Slice Usize) (lm : ms.val.length = (D.opens k.val).length) (hm : Under m ms.val) :
    adder.Adder.product_lists a k ms ⦃ r => r.val.length ≤ 3 ∧ ∀ l ∈ r.val, l.val.length ≤ 3 ∧ Under m l.val ⦄ := by
  have := usize_big
  have := g.sizes
  have gk := g.kids _ hk
  obtain ⟨o4, -, o1, o2⟩ := g.opens _ hk
  unfold adder.Adder.product_lists
  step with needs_p_spec h g as ⟨need, en⟩
  step with openings_spec a h g k hk need.deref (by simpa using en) as ⟨list, el⟩
  have ll : list.val.length = ms.val.length := by rw [lm, ← el, pairs_len]
  step with vec_read a.plan.nodes k (by rw [h.nn]; exact hk) as ⟨v, ev⟩
  have lv : v.len.val = (D.kids k.val).length := by simpa [ev] using h.len hk
  rw [clone_u, bind_tc_ok]
  step as ⟨last, elast⟩
  have put : ∀ (j : Usize) (it' : Span) (o : alloc.vec.Vec Usize), j.val < list.val.length → o.val.length ≤ j.val → (do
      let i ← ms.index_usize j; let o' ← o.push i; ok (cont (it', o')) :
      Result (ControlFlow _ (alloc.vec.Vec Usize))) ⦃ r => ∃ x o', x.val < m ∧ o'.val = o.val ++ [x] ∧ r = cont (it', o') ⦄ := by
    intro j it' o hj lo
    step with slice_at ms j (by omega) as ⟨x, hx⟩
    step with push_to o x (by omega) as ⟨o', eo⟩
    exact ⟨x, o', hm x hx, eo, rfl⟩
  unfold adder.Adder.product_lists_loop0
  refine spec_bind (index_loop _ (fun i (r : alloc.vec.Vec (alloc.vec.Vec Usize)) => r.val.length = i ∧
    ∀ l ∈ r.val, l.val.length ≤ 3 ∧ Under m l.val) (fun r => r.val.length ≤ 2 ∧ ∀ l ∈ r.val, l.val.length ≤ 3 ∧ Under m l.val)
    _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_) ?_
  · rintro i it it' r hi e ⟨lr, hr⟩
    simp only [adder.Adder.product_lists_loop0.body, e, bind_tc_ok]
    unfold adder.Adder.product_lists_loop0_loop0
    refine spec_bind (pick_loop list (PD.sel i.val) (·.val < m) _ ?_ ?_) ?_
    · intro j jt jt' o hj e' lo
      have ix := index_eq list j hj
      generalize list.val[j.val] = q at ix ⊢
      obtain ⟨q1, q2⟩ := q
      simp only [adder.Adder.product_lists_loop0_loop0.body, e', bind_tc_ok, Std.uncurry_apply_pair, ix]
      rw [sel_cases]
      split
      exacts [put j jt' o hj lo, (spec_ok _).2 rfl]
    · intro jt jt' o e'
      simp [adder.Adder.product_lists_loop0_loop0.body, e']
    rintro o ⟨lo, ho⟩
    step with push_to r o (by omega) as ⟨r', er⟩
    refine ⟨_, rfl, by simp [er, lr], fun l hl => ?_⟩
    rcases List.mem_append.1 (er ▸ hl) with hl | hl
    exacts [hr l hl, List.mem_singleton.1 hl ▸ ⟨by rw [lo, el]; exact o1 _ (by omega), ho⟩]
  · rintro it it' r e ⟨lr, hr⟩
    simp only [adder.Adder.product_lists_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by omega, hr⟩
  rintro r ⟨lr, hr⟩
  have nd : a.plan.digits.len.val = D.nd := by simpa using h.nd
  step as ⟨i, ei⟩
  step with vec_read need i (by rw [en]; omega) as ⟨b⟩
  split
  · unfold adder.Adder.product_lists_loop1
    refine spec_bind (pick_loop list (·.2) (·.val < m) _ ?_ ?_) ?_
    · intro j jt jt' o hj e' lo
      have ix := index_eq list j hj
      generalize list.val[j.val] = q at ix ⊢
      obtain ⟨q1, q2⟩ := q
      simp only [adder.Adder.product_lists_loop1.body, e', bind_tc_ok, Std.uncurry_apply_pair, ix]
      split
      exacts [put j jt' o hj lo, (spec_ok _).2 rfl]
    · intro jt jt' o e'
      simp [adder.Adder.product_lists_loop1.body, e']
    rintro o ⟨lo, ho⟩
    refine spec_mono (push_to r o (by omega)) fun r' er => ⟨by simp [er]; omega, fun l hl => ?_⟩
    rcases List.mem_append.1 (er ▸ hl) with hl | hl
    exacts [hr l hl, List.mem_singleton.1 hl ▸ ⟨by rw [lo, el]; exact o2, ho⟩]
  · exact (spec_ok _).2 ⟨by omega, hr⟩

theorem deal_node_spec (hw : Words64) (a : adder.Adder) {n : ℕ} (hf : Fit a n) (hn : n < 2 ^ 14) (h : PlanIs a.plan D) (g : D.Good)
    (k : Usize) (hk : k.val < D.nn) (ms : Slice Usize) (t : Usize) (ht : t.val + (D.opens k.val).length ≤ ms.val.length)
    (hm : Under a.wires.val.length ms.val) : adder.Adder.deal_node a k ms t ⦃ c a' =>
      c.val = (D.opens k.val).length ∧ Fit a' (n + 84) ∧ Core a a' ⦄ := by
  unfold adder.Adder.deal_node adder.Adder.deal_node_loop
  step with needs_p_spec h g as ⟨need, en⟩
  step with openings_spec a h g k hk need.deref (by simpa using en) as ⟨list, el⟩
  have ll : list.len.val = (D.opens k.val).length := by rw [← el, pairs_len]; simp
  step as ⟨i, ei⟩
  step as ⟨s, es, ls⟩
  step with product_lists_spec a h g k hk s (by have : s.val.length = i.val - t.val := ls; omega)
    (fun x hx => hm x (by rw [es] at hx; exact List.mem_of_mem_drop (List.mem_of_mem_take hx))) as ⟨ls, l3, hl⟩
  refine spec_bind (index_loop _ (fun l (x : adder.Adder) => Fit x (n + 28 * l) ∧ Core a x) (fun x => Fit x (n + 84) ∧ Core a x)
    _ _ _ (by simp) ⟨hf, .refl a⟩ ?_ ?_) fun x hx => (spec_ok _).2 ⟨ll, hx⟩
  · rintro l it it' x hl' e ⟨hx, cx⟩
    have hl' : l.val < ls.val.length := by simpa using hl'
    simp only [adder.Adder.deal_node_loop.body, e, bind_tc_ok]
    step with vec_at ls l hl' as ⟨v, hv⟩
    step with deal_sets_spec hw x hx (by omega) v.deref (by simpa using (hl v hv).1)
      (by simpa using (hl v hv).2.mono cx.2) as ⟨y, hy, cy⟩
    exact ⟨_, rfl, hy.mono (by omega), cx.trans cy⟩
  · rintro it it' x e ⟨hx, cx⟩
    simp only [adder.Adder.deal_node_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.mono (by simp; omega), cx⟩

theorem Said.trans {a b c : adder.Adder} (h : Said a b) (h' : Said b c) : Said a c := by
  refine ⟨?_, h.2.trans h'.2⟩
  have h1 := h.1; have h2 := h'.1
  simp only [still, Still.mk.injEq] at h1 h2 ⊢
  simp [h1, h2]
theorem Said.refl (a : adder.Adder) : Said a a := Core.refl a
theorem Said.built {a b : adder.Adder} (h : Said a b) {e} (hb : Built (still a) D a.wires.val.length e) :
    Built (still b) D b.wires.val.length e := by
  have := h.1
  rw [this]
  exact (show Built (still { a with pending := b.pending }) D _ e from ⟨hb.a, hb.pre, hb.lens, hb.lins⟩).mono h.2

theorem open_node_spec (a : adder.Adder) {n c e : ℕ} (hf : Fit a n) (hn : n < 2 ^ 14) (h : PlanIs a.plan D) (g : D.Good)
    (k : Usize) (hk : k.val < D.nn) (he : D.exs[k.val]! = e) (hb : Built (still a) D a.wires.val.length (e - 1))
    (hp : Pending (still a) a.wires.val.length c 35) (hc : c < 2 ^ 9) (need : Slice Bool) (en : need.val = D.needs)
    (out : Words) (lo : out.val.length ≤ 1536 * c) : adder.Adder.open_node a k need out ⦃ a' o =>
      o.val.length ≤ 1536 * (c + (D.opens k.val).length) ∧ Fit a' (n + 144) ∧ Said a a' ∧
      Pending (still a') a'.wires.val.length (c + (D.opens k.val).length) 35 ⦄ := by
  have := usize_big
  obtain ⟨o4, o1, -⟩ := g.opens _ hk
  unfold adder.Adder.open_node adder.Adder.open_node_loop
  step with openings_spec a h g k hk need en as ⟨list, el⟩
  have ll : list.val.length = (D.opens k.val).length := by rw [← el, pairs_len]
  refine index_loop _ (fun j (x : adder.Adder × Words) => x.2.val.length ≤ 1536 * (c + j) ∧ Fit x.1 (n + 36 * j) ∧ Said a x.1 ∧
    Pending (still x.1) x.1.wires.val.length (c + j) 35) _ _ _ _ (by simp) ⟨lo, hf, .refl a, hp⟩ ?_ ?_
  · rintro j it it' ⟨x, o⟩ hj e' ⟨l1, hx, sx, px⟩
    have hj : j.val < list.val.length := by simpa using hj
    dsimp only at l1 hx sx px
    have ep : x.plan = a.plan := Core.plan (a := { a with pending := x.pending }) sx
    have bx := sx.built hb
    have m := o1 (list.val[j.val].1.val, list.val[j.val].2) (by rw [← el]; exact List.mem_map_of_mem (List.getElem_mem hj))
    have ix := index_eq list j hj
    generalize list.val[j.val] = q at m ix
    obtain ⟨q1, q2⟩ := q
    obtain ⟨m1, m2⟩ := m
    dsimp only at m1 m2
    simp only [adder.Adder.open_node_loop.body, e', bind_tc_ok, Std.uncurry_apply_pair, ix, clone_lin, ep]
    step with vec_read a.plan.nodes k (by rw [h.nn]; exact hk) as ⟨v, ev⟩
    step with vec_read v _ (by rw [ev, h.len hk]; exact m1) as ⟨u, eu⟩
    have eu : u.val = (D.kids k.val)[q1.val]! := by rw [eu, ev, h.at hk]
    obtain ⟨k1, k2⟩ := g.kid hk m1
    have lin := bx.lins u.val (by omega) (by rw [eu, ← he]; exact k2)
    refine spec_bind (Pₘ := LinOk x.role x.words.val x.wires.val.length 35) ?_ fun y hy => ?_
    · split
      · rename_i b
        exact spec_bind (vec_read x.p u (by have := bx.lens.2; simp only [still] at this; omega)) fun y ey =>
          (spec_ok _).2 (ey ▸ (lin.2 (eu ▸ m2 b)).mono le_rfl (by omega))
      · exact spec_bind (vec_read x.g u (by have := bx.lens.1; simp only [still] at this; omega)) fun y ey =>
          (spec_ok _).2 (ey ▸ lin.1.mono le_rfl (D.cap_le _).2)
    refine spec_bind (say_spec x hx (by omega) y le_rfl (by omega) hy px (by omega)) ?_
    rintro ⟨msg, z⟩ ⟨p1, p2, p3, p4⟩
    simp only [Std.uncurry_apply_pair]
    step with extend_spec' core.clone.CloneU64 (fun _ => rfl) o msg.deref (by simp; omega) as ⟨o', eo⟩
    exact ⟨_, rfl, by simp [eo]; omega, p2.mono (by omega), sx.trans p3, p4⟩
  · rintro it it' ⟨x, o⟩ e' ⟨l1, hx, sx, px⟩
    simp only [adder.Adder.open_node_loop.body, e', bind_tc_ok]
    have : list.len.val = (D.opens k.val).length := by simpa using ll
    rw [this] at l1 hx px
    exact (spec_ok _).2 ⟨_, rfl, l1, hx.mono (by omega), sx, px⟩

/-- The fields that joining a node leaves alone. -/
def Joined (a a' : adder.Adder) : Prop := Core { a with g := a'.g, p := a'.p } a'
/-- The values of the digits, and of the nodes that P names. -/
def Known (a : adder.Adder) (D : PD) (P : ℕ → Prop) : Prop := a.g.val.length = D.nd + D.nn ∧ a.p.val.length = D.nd + D.nn ∧
  ∀ c < D.nd + D.nn, P c → LinOk a.role a.words.val a.wires.val.length (D.cap c) a.g.val[c]! ∧
    (c < D.nd ∨ D.needs[c]! = true → LinOk a.role a.words.val a.wires.val.length 7 a.p.val[c]!)
theorem combine_node_spec (hw : Words64) (a : adder.Adder) {n : ℕ} {P : ℕ → Prop} (hf : Fit a n) (hn : n < 2 ^ 14)
    (h : PlanIs a.plan D) (g : D.Good) (k : Usize) (hk : k.val < D.nn) (hP : ∀ c, D.Done (D.exs[k.val]! - 1) c → P c)
    (hb : Known a D P) (need : Slice Bool) (en : need.val = D.needs) (vs : Slice (Words × Usize)) (t : Usize)
    (ht : t.val + (D.opens k.val).length ≤ vs.val.length) (hv : Opened a.role a.words.val a.wires.val.length vs.val) :
    adder.Adder.combine_node a k need vs t ⦃ c a' => c.val = (D.opens k.val).length ∧ Fit a' (n + 84) ∧ Joined a a' ∧
      Known a' D fun c => P c ∨ c = D.nd + k.val ⦄ := by
  have := usize_big
  have := g.sizes
  have := vs.property
  obtain ⟨k2, k3, -, -, -, k6⟩ := g.kids _ hk
  obtain ⟨o4, -, o1, o2⟩ := g.opens _ hk
  have nd : a.plan.digits.len.val = D.nd := by simpa using h.nd
  unfold adder.Adder.combine_node
  step with openings_spec a h g k hk need en as ⟨list, el⟩
  have ll : list.val.length = (D.opens k.val).length := by rw [← el, pairs_len]
  step with vec_read a.plan.nodes k (by rw [h.nn]; exact hk) as ⟨v, ev⟩
  have lv : v.val.length = (D.kids k.val).length := ev ▸ h.len hk
  simp only [clone_u, clone_lin, bind_tc_ok]
  step as ⟨last, elast⟩
  have elast : last.val = (D.kids k.val).length - 1 := by simpa [lv] using elast
  step with vec_read v last (by omega) as ⟨u, eu⟩
  have eu : u.val = (D.kids k.val)[(D.kids k.val).length - 1]! := by rw [eu, ev, h.at hk, elast]
  obtain ⟨c1, c2⟩ := g.kid hk (show (D.kids k.val).length - 1 < _ by omega)
  rw [← eu] at c1 c2 k6
  step with vec_read a.g u (by rw [hb.1]; omega) as ⟨g0, e0⟩
  have put : ∀ (j : Usize) (it' : Span) (o : alloc.vec.Vec (Words × Usize)), j.val < list.val.length → o.val.length ≤ j.val → (do
      let i ← t + j; let p ← vs.index_usize i; let p1 ← (BuiltinClone (Words × Usize)).clone p; let o' ← o.push p1
      ok (cont (it', o')) : Result (ControlFlow _ (alloc.vec.Vec (Words × Usize)))) ⦃ r => ∃ x o', x ∈ vs.val ∧
        o'.val = o.val ++ [x] ∧ r = cont (it', o') ⦄ := by
    intro j it' o hj lo
    step as ⟨i, ei⟩
    step with slice_at vs i (by omega) as ⟨x, hx⟩
    simp only [BuiltinClone, bind_tc_ok]
    step with push_to o x (by omega) as ⟨o', eo⟩
    exact ⟨_, o', hx, eo, rfl⟩
  unfold adder.Adder.combine_node_loop0
  refine spec_bind (index_loop _ (fun i (x : adder.Adder × adder.Lin) => Fit x.1 (n + 28 * i) ∧ Core a x.1 ∧
      LinOk a.role a.words.val x.1.wires.val.length (D.cap u.val + 7 * i) x.2)
    (fun x => Fit x.1 (n + 56) ∧ Core a x.1 ∧ LinOk a.role a.words.val x.1.wires.val.length (D.cap (D.nd + k.val)) x.2) _ _ _
    (by simp) ⟨hf, .refl a, e0 ▸ (hb.2.2 _ (by omega) (hP _ c2)).1⟩ ?_ ?_) ?_
  · rintro i it it' ⟨x, y⟩ hi e ⟨hx, cx, hy⟩
    dsimp only at hx cx hy
    simp only [adder.Adder.combine_node_loop0.body, e, bind_tc_ok]
    unfold adder.Adder.combine_node_loop0_loop0
    refine spec_bind (pick_loop list (PD.sel i.val) (· ∈ vs.val) _ ?_ ?_) ?_
    · intro j jt jt' o hj e' lo
      have ix := index_eq list j hj
      generalize list.val[j.val] = q at ix ⊢
      obtain ⟨q1, q2⟩ := q
      simp only [adder.Adder.combine_node_loop0_loop0.body, e', bind_tc_ok, Std.uncurry_apply_pair, ix]
      rw [sel_cases]
      split
      exacts [put j jt' o hj lo, (spec_ok _).2 rfl]
    · intro jt jt' o e'
      simp [adder.Adder.combine_node_loop0_loop0.body, e']
    rintro o ⟨lo, ho⟩
    refine spec_bind (expand_spec hw x hx (by omega) o.deref (by rw [deref_val, lo, el]; exact o1 _ (by omega))
      fun z hz => by rw [cx.role, cx.words]; exact ⟨(hv z (ho z (by simpa using hz))).1.trans_le cx.2,
        (hv z (ho z (by simpa using hz))).2⟩) ?_
    rintro ⟨z, x'⟩ ⟨p1, p2, p3⟩
    have c' := cx.trans p3
    have := D.cap_le u.val
    simp only [Std.uncurry_apply_pair]
    step with sum_spec x' (L := D.cap u.val + 7 * i.val) (L' := 7) y z (by rw [c'.role, c'.words]; exact hy.mono p3.2 le_rfl)
      (by rw [p3.role, p3.words]; exact p1) (by omega) as ⟨s, hs⟩
    exact ⟨_, rfl, p2.mono (by omega), c', by rw [c'.role, c'.words] at hs; exact hs.mono le_rfl (by omega)⟩
  · rintro it it' ⟨x, y⟩ e ⟨hx, cx, hy⟩
    simp only [adder.Adder.combine_node_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.mono (by omega), cx, hy.mono le_rfl (by omega)⟩
  rintro ⟨x, y⟩ ⟨hx, cx, hy⟩
  dsimp only at hx cx hy
  have fin : ∀ (z : adder.Adder) (q : adder.Lin) (g' p' : alloc.vec.Vec adder.Lin), Fit z (n + 84) → Core x z →
      (D.needs[D.nd + k.val]! = true → LinOk a.role a.words.val z.wires.val.length 7 q) →
      g'.val = z.g.val.set (D.nd + k.val) y → p'.val = z.p.val.set (D.nd + k.val) q →
      list.len.val = (D.opens k.val).length ∧ Fit { z with g := g', p := p' } (n + 84) ∧ Joined a { z with g := g', p := p' } ∧
        Known { z with g := g', p := p' } D fun c => P c ∨ c = D.nd + k.val := by
    intro z q g' p' hz cz hq eg ep
    have c' := cx.trans cz
    have s := c'.1
    have eg' : z.g = a.g := congrArg Still.g s
    have ep' : z.p = a.p := congrArg Still.p s
    refine ⟨by simpa using ll, ⟨⟨hz.1.words, hz.1.streams, hz.1.wires, hz.1.products, hz.1.out, hz.1.inbox⟩, hz.2⟩,
      ⟨by simp only [still, Still.mk.injEq] at s ⊢; simp [s], c'.2⟩, by simp [eg, eg', hb.1], by simp [ep, ep', hb.2.1],
      fun c hc hc' => ?_⟩
    dsimp only
    rw [eg, ep, eg', ep', c'.role, c'.words, set_at _ _ _ _ (by rw [hb.1]; omega), set_at _ _ _ _ (by rw [hb.2.1]; omega)]
    by_cases e : c = D.nd + k.val
    · subst e
      simp only [if_true]
      exact ⟨hy.mono cz.2 le_rfl, fun r => hq (r.resolve_left (by omega))⟩
    · simp only [if_neg e]
      have := hb.2.2 c hc (hc'.resolve_right e)
      exact ⟨this.1.mono c'.2 le_rfl, fun r => (this.2 r).mono c'.2 le_rfl⟩
  simp only [Std.uncurry_apply_pair]
  step as ⟨i2, e2⟩
  step with slice_read need i2 (by rw [en]; omega) as ⟨b, eb⟩
  have gx : x.g.val.length = D.nd + D.nn := cx.g ▸ hb.1
  have px : x.p.val.length = D.nd + D.nn := cx.p ▸ hb.2.1
  split
  · unfold adder.Adder.combine_node_loop1
    refine spec_bind (pick_loop list (·.2) (· ∈ vs.val) _ ?_ ?_) ?_
    · intro j jt jt' o hj e' lo
      have ix := index_eq list j hj
      generalize list.val[j.val] = q at ix ⊢
      obtain ⟨q1, q2⟩ := q
      simp only [adder.Adder.combine_node_loop1.body, e', bind_tc_ok, Std.uncurry_apply_pair, ix]
      split
      exacts [put j jt' o hj lo, (spec_ok _).2 rfl]
    · intro jt jt' o e'
      simp [adder.Adder.combine_node_loop1.body, e']
    rintro o ⟨lo, ho⟩
    refine spec_bind (expand_spec hw x hx (by omega) o.deref (by rw [deref_val, lo, el]; exact o2)
      fun z hz => by rw [cx.role, cx.words]; exact ⟨(hv z (ho z (by simpa using hz))).1.trans_le cx.2,
        (hv z (ho z (by simpa using hz))).2⟩) ?_
    rintro ⟨q, z⟩ ⟨p1, p2, p3⟩
    simp only [Std.uncurry_apply_pair]
    step as ⟨i4, e4⟩
    step with vec_write z.g i4 (by rw [Core.g p3]; omega) as ⟨_, b1, _, h1⟩
    step as ⟨i5, e5⟩
    step with vec_write z.p i5 (by rw [Core.p p3]; omega) as ⟨_, b2, _, h2⟩
    exact fin z q _ _ p2 p3 (fun _ => by rw [cx.role, cx.words] at p1; exact p1) (by rw [h1, e4, nd]) (by rw [h2, e5, nd])
  · rename_i c
    step as ⟨i4, e4⟩
    step with vec_write x.g i4 (by omega) as ⟨_, b1, _, h1⟩
    step as ⟨i5, e5⟩
    step with vec_write x.p i5 (by omega) as ⟨_, b2, _, h2⟩
    exact fin x _ _ _ (hx.mono (by omega)) (.refl x) (fun r => absurd (by rw [eb, en, e2, nd]; exact r) c)
      (by rw [h1, e4, nd]) (by rw [h2, e5, nd])

end Refine.Stateless.Total
