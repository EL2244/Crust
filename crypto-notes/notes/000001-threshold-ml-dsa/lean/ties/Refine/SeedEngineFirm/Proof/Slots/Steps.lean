import Refine.SeedEngineFirm.Proof.Slots.Levels
import Refine.SeedEngine.Proof.Check.BatchWhole
/-! # Tested wires and terms -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Slots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Field R T} {P : Plan} {t : Test} {s : store.Store} {x : Mem}

/-- The points of a whole wire, and the reply to a place. -/
theorem whole_of {B : check.Big T} (L : Levels C B) (hs : Stands P s x) {a : Wire} {n : ℕ} (ha : IsWire P a.val C.whole n) (t : (x.points a.val).There) :
    store.Store.point s a ⦃ d => B.WholeInst.of d ⦃ r => Are C.good C.el r.val (C.values (x.points a.val)) ∧ r.val.length = n ⦄ ⦄ :=
  spec_mono (point_whole (C := C.toChecks) hs ha) fun d hd => L.whole.of _ _ _ d _ hd t
theorem holds_of {B : check.Big T} (L : Levels C B) {d y} (h : C.Holds d y ∨ d = .None ∧ y = []) : B.WholeInst.of d ⦃ r => Are C.good C.el r.val y ⦄ := by
  rcases h with ⟨l, rfl, h⟩ | ⟨rfl, rfl⟩
  exacts [spec_mono (L.read.1 l) fun r e => e ▸ h, spec_mono L.read.2 fun r e => e ▸ are_nil]
theorem wrap_holds {B : check.Big T} (L : Levels C B) {v : alloc.vec.Vec T} {y} (h : Are C.good C.el v.val y) : B.WholeInst.wrap v ⦃ d => C.Holds d y ⦄ := by
  rw [L.wrap]; exact (spec_ok _).2 ⟨v, rfl, h⟩
/-- After the last level no group is left. -/
theorem Side.ended {c p} (ht : TestOk C P t) (h : Side C P t t.blocks.val.length c p) (y) : (p y).xs = [] ∧ (p y).ys = [] := by
  have k : c.groups.entries.val = [] := by
    by_contra k
    obtain ⟨h0, e | ⟨e, sp⟩⟩ := (h.grouped.2.2.1 k).1
    · exact h0 (List.eq_nil_of_length_eq_zero e)
    · have := (ht.counts.2.2.2 sp).2.1; omega
  obtain ⟨a, b⟩ := (h.parts y).1 (List.eq_nil_of_length_eq_zero (by simpa [k] using h.first))
  exact ⟨by simp [a, leftLanes, k], by simp [b, rightLanes, k]⟩
theorem Sides.ends {σ} {u : List (check.Side T)} (ht : TestOk C P t) (hc : Sides C P t t.blocks.val.length u σ) {k} (hk : k < u.length) :
    left C σ x k = (u[k].x.val.map C.el).getD 0 0 ∧ right C σ x k = (u[k].y.val.map C.el).getD 0 0 ∧ Is C.good C.el u[k].z (claimed σ x k) := by
  obtain ⟨p, ep, hp⟩ := hc.at hk
  obtain ⟨a, b, e, -⟩ := hp.main x.points
  obtain ⟨e1, e2⟩ := first_entry (C := C.toChecks) _ (hp.ended ht x.points).1
  exact ⟨by simp only [left, ep, Option.elim_some, e1, a], by simp only [right, ep, Option.elim_some, e2, b], hp.goods.1, by simp [claimed, ep, e]⟩
theorem Sides.left {σ} {u : List (check.Side T)} (ht : TestOk C P t) (hc : Sides C P t t.blocks.val.length u σ) {a} (ha : a ∈ t.lasts.val) :
    ∃ d, u[a.slot.val]? = some d ∧ ∃ h : 0 < d.x.val.length, Is C.good C.el d.x.val[0] (left C σ x a.slot.val) := by
  have hk : a.slot.val < u.length := hc.1 ▸ (ht.lasts.2.2.2 a ha).1
  obtain ⟨p, -, hp⟩ := hc.at hk
  have h0 := List.length_pos_iff.2 (hc.2.2 a ha _ (List.getElem?_eq_getElem hk))
  exact ⟨_, List.getElem?_eq_getElem hk, h0, (hc.ends (x := x) ht hk).1 ▸ (are_self hp.goods.2.1).get h0⟩

theorem TestOk.lasts_le (ht : TestOk C P t) : t.lasts.val.length ≤ 32 := by
  have k : (t.lasts.val.map (·.slot.val)).Nodup := List.pairwise_map.2 ((List.pairwise_map.1 ht.lasts.1).imp fun h => Nat.ne_of_lt h)
  have := k.length_le_of_subset (l₂ := List.range 32) fun j m => by
    obtain ⟨a, ma, rfl⟩ := List.mem_map.1 m
    have := (ht.lasts.2.2.2 a ma).1
    obtain ⟨_, _, _, _, _, _, _⟩ := ht.plan.1
    simp; omega
  simpa using this

theorem tested_spec {B : check.Big T} (L : Laws C P B) (ht : TestOk C P t) (hs : Stands P s x) {σ} {c : Slice (check.Side T)}
    (hc : Sides C P t t.blocks.val.length c.val σ) (ho : ∀ a ∈ t.lasts.val, (shownAt P x a.place.val).There) :
    check.slots.tested B c P t s ⦃ a b => Are C.good C.el a.val (t.lasts.val.map fun a => left C σ x a.slot.val - opened C P x a) ∧
      Are C.good C.el b.val ((List.range P.terms.slots.val).map (rowsAt C P t σ x)) ⦄ := by
  have h := L.whole
  obtain ⟨z, hz, zero⟩ := h.zero
  have s16 : P.terms.slots.val ≤ 31 := by obtain ⟨_, _, _, _, _, _, _⟩ := ht.plan.1; omega
  have ll := ht.lasts_le
  have cl := hc.1
  let g (k : ℕ) : R := if t.lasts.val = [] then rowsAt C P t σ x k else -claimed σ x k
  unfold check.slots.tested check.slots.tested_loop0 check.slots.tested_loop1
  refine spec_bind (SeedEngineFirm.Proof.list_loop _ C.el g C.good _ _ rfl ?_ ?_) fun rows hr => ?_
  · intro k it it' u hk e lu
    have hk : k.val < c.val.length := by simpa using hk
    obtain ⟨p, ep, hp⟩ := hc.at hk
    simp only [check.slots.tested_loop0.body, e, bind_tc_ok, alloc.vec.Vec.is_empty]
    refine spec_bind (Pₘ := fun r => Is C.good C.el r (g k.val + claimed σ x k.val)) ?_ fun all ha => ?_
    · split
      · next e0 =>
        step as ⟨d, ed⟩
        step as ⟨d', ed'⟩
        subst ed ed'
        refine spec_mono (h.dot _ _ (by simpa using hp.goods.2.1) (by simpa using hp.goods.2.2.1) (by simpa using hp.lengths.1)) fun r hr => ⟨hr.1, hr.2.trans ?_⟩
        obtain ⟨a, b, -⟩ := hp.main x.points
        obtain ⟨xs, ys⟩ := hp.ended ht x.points
        have e0 : t.lasts.val = [] := by simpa using e0
        simp [g, rowsAt, e0, claimed, ep, error_eq (C := C.toChecks) (p x.points) (by simp [xs]), xs, ys, a, b, SeedEngine.dot]
      · next e0 => rw [hz]; exact (spec_ok _).2 (by simpa [g, show t.lasts.val ≠ [] by simpa using e0] using zero)
    step as ⟨d, ed⟩
    subst ed
    refine spec_bind (h.minus' ha (hc.ends (x := x) ht hk).2.2) fun y hy => ?_
    step as ⟨u', eu⟩
    exact ⟨u', y, rfl, eu, by simpa using hy.2, hy.1⟩
  · intro it it' u e
    simp [check.slots.tested_loop0.body, e]
  have lr : rows.val.length = P.terms.slots.val := by simpa [cl] using congrArg List.length hr.1
  refine index_loop _ (fun k (r : alloc.vec.Vec T × alloc.vec.Vec T) =>
    Are C.good C.el r.1.val ((t.lasts.val.take k).map fun a => left C σ x a.slot.val - opened C P x a) ∧ Tally C.good C.el r.2.val P.terms.slots.val
      fun j => g j + (((t.lasts.val.take k).filter (·.slot.val = j)).map fun a => opened C P x a * right C σ x j).sum) _ _ _ _ (by simp)
    ⟨are_nil, lr, hr.2, fun j hj => by rw [hr.1, getD_range_map, if_pos (by simpa [cl] using hj)]; simp⟩ ?_ ?_
  · rintro k it it' ⟨u, v⟩ hk e ⟨hu, hv⟩
    have hk : k.val < t.lasts.val.length := by simpa using hk
    have m := List.getElem_mem hk
    obtain ⟨sl, -, -, pl, w, ew, hw⟩ := ht.lasts.2.2.2 _ m
    have lu : u.val.length = k.val := by rw [hu.length]; simp; omega
    have lv := hv.1
    simp only [check.slots.tested_loop1.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    step as ⟨a', ea'⟩
    subst ea ea'
    step with step_at _ pl as ⟨st, est⟩
    have th := ho _ m
    simp only [est, Option.mem_def.1 ew, shownAt, Option.elim_some] at th ⊢
    refine spec_bind (public_whole (C := C.toChecks) hs hw) fun d hd => spec_bind (h.of _ _ _ d _ hd th) fun o ho' => ?_
    refine spec_bind (slice_is ho'.1 _ (by simp [ho'.2])) fun y hy => ?_
    replace hy : Is C.good C.el y (opened C P x t.lasts.val[k.val]) := by simpa [opened, shownAt, Option.mem_def.1 ew] using hy
    step as ⟨d1, e1⟩
    obtain ⟨_, e2, h0, hx⟩ := hc.left (x := x) ht m
    obtain rfl : _ = d1 := by simpa [e1, List.getElem?_eq_getElem (show t.lasts.val[k.val].slot.val < c.val.length by omega)] using e2.symm
    obtain ⟨p, -, hp⟩ := hc.at (k := t.lasts.val[k.val].slot.val) (by omega)
    have ly := hp.lengths.1
    step as ⟨x0, ex⟩
    refine spec_bind (h.minus' (ex ▸ hx) hy) fun y1 h1 => ?_
    step as ⟨u', eu⟩
    step as ⟨y2, e3⟩
    step as ⟨d2, ed2⟩
    subst ed2 e1
    refine spec_bind (vec_is (are_self hp.goods.2.2.1) _ (by simpa [← ly] using h0)) fun y3 h3 => spec_bind (h.times' hy h3) fun y4 h4 => ?_
    refine spec_bind (h.plus' (e3 ▸ hv.get (i := t.lasts.val[k.val].slot.val) (by omega)) h4) fun y5 h5 => ?_
    step as ⟨_, back, _, eb⟩
    refine ⟨_, rfl, by rw [eu, List.take_succ_eq_append_getElem hk, List.map_append]; exact hu.push h1, ?_⟩
    rw [eb, alloc.vec.Vec.set_val_eq]
    refine (hv.set h5).congr fun j _ => ?_
    rw [List.take_succ_eq_append_getElem hk, List.filter_append, List.map_append, List.sum_append, ← add_assoc]
    by_cases e1 : t.lasts.val[k.val].slot.val = j
    · subst e1; simp [(hc.ends (x := x) ht (k := t.lasts.val[k.val].slot.val) (by omega)).2.1]
    · simp [e1]
  · rintro it it' ⟨u, v⟩ e ⟨hu, hv⟩
    simp only [check.slots.tested_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by simpa using hu, hv.2.1, ext_getD (by simp [hv.1]) fun j hj => ?_⟩
    have hj : j < P.terms.slots.val := by simpa [hv.1] using hj
    rw [hv.2.2 j hj, getD_range_map, if_pos hj]
    by_cases e0 : t.lasts.val = [] <;> simp [g, rowsAt, e0, lastsIn, sub_eq_neg_add]

variable {I : check.slots.Weighed T}
theorem blinded_spec (L : Weighs C P I) (ht : TestOk C P t) (hs : Stands P s x) (me : Usize) (hm : me.val < P.terms.n.val)
    (b : Slice (Option Wire)) (hb : b.val.length ≤ P.terms.slots.val) (hw : ∀ a, some a ∈ b.val → IsWire P a.val C.whole 1 ∧ (x.points a.val).There)
    {p : Slice T} {y} (hp : Are C.good C.el p.val y) :
    check.slots.blinded I P s me b p ⦃ r => Is C.good C.el r (blinded C P x me.val b.val (y.getD · 0)) ⦄ := by
  have h := L.whole
  obtain ⟨z, hz, zero⟩ := h.zero
  unfold check.slots.blinded check.slots.blinded_loop
  simp only [hz, bind_tc_ok]
  refine index_loop _ (fun k o => Is C.good C.el o (∑ j ∈ range k, b.val[j]?.elim 0 fun a => a.elim 0 fun a =>
    C.weight P.terms (preparers P) me.val j * (head C x a * y.getD j 0))) _ _ _ _ (by simp) (by simpa using zero) ?_ ?_
  · intro k it it' o hk e ho
    have hk : k.val < b.val.length := by simpa using hk
    simp only [check.slots.blinded_loop.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    rw [sum_range_succ, List.getElem?_eq_getElem hk, ← ea]
    cases a with
    | none => exact (spec_ok _).2 ⟨_, rfl, by simpa using ho⟩
    | some a =>
      obtain ⟨w, th⟩ := hw a (ea ▸ List.getElem_mem hk)
      dsimp only
      split
      · next lt =>
        refine spec_bind (L.weight _ me k ht.plan.1 ht.plan.2.1 hm (by omega)) fun w1 h1 => spec_bind (whole_of L.toLevels hs w th) fun d hd => ?_
        refine spec_bind hd fun q hq => spec_bind (slice_is hq.1 _ (by simp [hq.2])) fun y1 h2 => spec_bind (slice_is hp k (by scalar_tac)) fun y2 h3 => ?_
        refine spec_bind (h.times' h2 h3) fun y3 h4 => spec_bind (h.times' h1 h4) fun y4 h5 => spec_bind (h.plus' ho h5) fun y5 h6 => ?_
        exact (spec_ok _).2 ⟨_, rfl, h6⟩
      · next lt => exact (spec_ok _).2 ⟨_, rfl, by rw [Option.elim_some, Option.elim_some, getD_past (by rw [← hp.length]; scalar_tac)]; simpa using ho⟩
  · intro it it' o e ho
    simp only [check.slots.blinded_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [blinded, sum_mapIdx]; simpa using ho⟩

theorem terms_spec (W : Words64) (L : Weighs C P I) (ht : TestOk C P t) (hs : Stands P s x) {σ}
    {c : Slice (check.Side T)} (hc : Sides C P t t.blocks.val.length c.val σ) (hb : BlindsThere P t x) (me : Usize) (hm : me.val < P.terms.n.val)
    {gap y} (hg : C.Holds gap y ∨ gap = .None ∧ y = []) :
    check.slots.terms I c P t s me gap ⦃ r => Are C.good C.el r.val (terms C P t σ x me.val y) ⦄ := by
  have h := L.whole
  have um := umax W
  have ll := ht.lasts_le
  have bl : ∀ l : alloc.vec.Vec (Option Wire), l.val ∈ [t.rows.val, t.gap.val] → l.deref.val.length ≤ P.terms.slots.val ∧
      ∀ a, some a ∈ l.deref.val → IsWire P a.val C.whole 1 ∧ (x.points a.val).There := fun l m => by
    obtain ⟨k, w⟩ := ht.blinds _ m
    refine ⟨by rcases k with k | k <;> simp [k], fun a ha => ⟨w a (by simpa using ha), hb.2 a ?_⟩⟩
    rcases List.mem_pair.1 m with e | e <;> simp [← e, show some a ∈ l.val by simpa using ha]
  unfold check.slots.terms check.slots.terms_loop
  refine spec_bind (tested_spec L.toLaws ht hs hc fun a m => (hb.1 a m).1) ?_
  rintro ⟨lasts, rows⟩ ⟨hl, hr⟩
  have e1 : lasts.val.length = t.lasts.val.length := by simpa using hl.length
  step
  refine spec_bind (index_loop _ (fun k (o : alloc.vec.Vec T) => Are C.good C.el o.val ((t.lasts.val.take k).map fun a =>
    C.weight P.terms (preparers P) me.val a.slot.val * (head C x a.blind * (left C σ x a.slot.val - opened C P x a))))
    (fun r => r.1 = P ∧ Are C.good C.el r.2.val (t.lasts.val.map fun a =>
    C.weight P.terms (preparers P) me.val a.slot.val * (head C x a.blind * (left C σ x a.slot.val - opened C P x a)))) _ _ _ (by simp) are_nil ?_ ?_) ?_
  · intro k it it' o hk e ho
    have hk : k.val < t.lasts.val.length := by simpa [e1] using hk
    have m := List.getElem_mem hk
    obtain ⟨sl, -, w, -⟩ := ht.lasts.2.2.2 _ m
    have lo : o.val.length = k.val := by rw [ho.length]; simp; omega
    simp only [check.slots.terms_loop.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    subst ea
    refine spec_bind (L.weight _ me _ ht.plan.1 ht.plan.2.1 hm sl) fun w1 h1 => ?_
    step as ⟨a, ea⟩
    subst ea
    refine spec_bind (whole_of L.toLevels hs w (hb.1 _ m).2) fun d hd => spec_bind hd fun q hq => ?_
    refine spec_bind (slice_is hq.1 _ (by simp [hq.2])) fun y1 h2 => spec_bind (vec_is hl k (by omega)) fun y2 h3 => ?_
    refine spec_bind (h.times' h2 h3) fun y3 h4 => spec_bind (h.times' h1 h4) fun y4 h5 => ?_
    step as ⟨o', eo⟩
    refine ⟨_, rfl, ?_⟩
    rw [eo, List.take_succ_eq_append_getElem hk, List.map_append]
    exact ho.push (by simpa [head, preparers, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using h5)
  · intro it it' o e ho
    simp only [check.slots.terms_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa [e1] using ho⟩
  rintro ⟨Q, o⟩ ⟨eQ, ho⟩
  obtain rfl : P = Q := eQ.symm
  have lo : o.val.length ≤ 32 := by rw [ho.length]; simpa using ll
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok]
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec T => r.val.length ≤ 33 ∧ Are C.good C.el r.val (o.val.map C.el ++
    if t.rows.val = [] then [] else [blinded C P x me.val t.rows.val (rowsAt C P t σ x)])) ?_ fun o2 h2 => ?_
  · split
    · next k => exact (spec_ok _).2 ⟨by omega, by simpa [show t.rows.val = [] by simpa using k] using are_self ho.1⟩
    · next k =>
      obtain ⟨b1, b2⟩ := bl t.rows (by simp)
      refine spec_bind (blinded_spec L ht hs me hm _ b1 b2 (p := rows.deref) (by simpa using hr)) fun r h1 => ?_
      refine spec_mono (alloc.vec.Vec.push_spec o r (by scalar_tac)) fun u eu => ⟨by simp [eu]; omega, ?_⟩
      rw [eu, if_neg (by simpa using k)]
      refine (are_self ho.1).push ⟨h1.1, h1.2.trans ?_⟩
      simp only [blinded, sum_mapIdx, deref_val] at b1 ⊢
      exact sum_congr rfl fun j hj => by rw [getD_range_map, if_pos ((mem_range.1 hj).trans_le b1)]
  rw [show o.val.map C.el = _ from ho.2] at h2
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec T => Are C.good C.el r.val (terms C P t σ x me.val y)) ?_ fun o3 h3 =>
    spec_bind (h.wipe_vec _) fun _ _ => spec_bind (h.wipe_vec _) fun _ _ => (spec_ok _).2 h3
  split
  · next k => exact (spec_ok _).2 (by simpa [terms, show t.gap.val = [] by simpa using k] using h2.2)
  · next k =>
    obtain ⟨b1, b2⟩ := bl t.gap (by simp)
    refine spec_bind (holds_of L.toLevels hg) fun q hq => spec_bind (blinded_spec L ht hs me hm _ b1 b2 hq) fun r h1 => ?_
    refine spec_mono (alloc.vec.Vec.push_spec o2 r (by have := h2.1; scalar_tac)) fun u eu => ?_
    rw [eu, terms, if_neg (show ¬ t.gap.val = [] by simpa using k), ← List.append_assoc]
    exact h2.2.push (by simpa using h1)

theorem total_spec (L : Weighs C P I) (hP : Valid P.terms) (hU : preparers P < 2 ^ P.terms.n.val) (me : Usize)
    (hm : me.val < P.terms.n.val) {a : Slice T} {y word w} (ha : Are C.good C.el a.val y) (hw : C.Holds word [w]) :
    check.slots.total I P me a word ⦃ d => C.Holds d [C.weight P.terms (preparers P) me.val 0 * w + y.sum] ⦄ := by
  have h := L.whole
  unfold check.slots.total check.slots.total_loop
  refine spec_bind (L.weight _ me _ hP hU hm hP.2.2.2.2.1) fun u hu => spec_bind (holds_of L.toLevels (.inl hw)) fun q hq => ?_
  refine spec_bind (slice_is hq _ (by simp [hq.length])) fun y1 h1 => spec_bind (h.times' hu h1) fun o ho => ?_
  refine spec_bind (index_loop _ (fun k o => Is C.good C.el o (C.weight P.terms (preparers P) me.val 0 * w + (y.take k).sum))
    (fun o => Is C.good C.el o (C.weight P.terms (preparers P) me.val 0 * w + y.sum)) _ _ _ (by simp) (by simpa [preparers] using ho) ?_ ?_) fun r hr => ?_
  · intro k it it' o hk e ho
    have hk : k.val < a.val.length := by simpa using hk
    simp only [check.slots.total_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_is ha k hk) fun y2 h2 => spec_bind (h.plus' ho h2) fun y3 h3 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have hk' : k.val < y.length := ha.length ▸ hk
    rwa [List.take_succ_eq_append_getElem hk', List.sum_append, List.sum_singleton, ← add_assoc, ← List.getD_eq_getElem _ 0 hk']
  · intro it it' o e ho
    simp only [check.slots.total_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [ha.length] using ho⟩
  simp only [lift, bind_tc_ok]
  exact wrap_holds L.toLevels (by simpa [alloc.slice.Slice.into_vec] using are_nil.push hr)

end Refine.SeedEngineFirm.Slots
