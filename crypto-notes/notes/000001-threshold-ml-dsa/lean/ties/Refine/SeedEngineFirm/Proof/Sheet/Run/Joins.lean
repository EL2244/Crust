import Refine.SeedEngineFirm.Proof.Sheet.Run.Shorts
/-! # The dots of a vector modulo p -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Sheet.Run
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit members
open Common (Bytes)
open Prove (Rows Book IsRows IsBook)
open seed_engine.firm.account.sheet (Sheet)
open Vectors (triples)
open Fit (slice_at vec_at slice_put Cells cells_loop nats_bang take_next at_mem)
open Prove (Grid IsGrid Shorts)
open seed_engine.firm.account (rows.read_by)
variable {c : Scene} {p : Page} {st : store.Store} {l : Load} {s : Sheet} {a : program.firm.Load} {w : Making} {lin : List Fs}

theorem read_by_spec (v : Slice Step) (d : Dot) (b : Bool) : rows.read_by v d b ⦃ r => (r = true ↔ b = true ∨ ∃ s ∈ v.val, s.inner = some d) ⦄ := by
  unfold rows.read_by firm.account.rows.read_by_loop
  refine index_loop _ (fun k (r : Bool) => r = true ↔ b = true ∨ ∃ s ∈ v.val.take k, s.inner = some d) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e k
    have hi : i.val < v.val.length := by simpa using hi
    simp only [firm.account.rows.read_by_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at v i hi, After.option_is After.dot_is, getElem!_pos v.val i.val hi]
    exact (spec_ok _).2 ⟨_, rfl, by simp only [Bool.or_eq_true, k, After.is_true, List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton,
      or_and_right, exists_or, exists_eq_left, or_assoc]⟩
  · intro it it' r e k
    simp only [firm.account.rows.read_by_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using k⟩
/-- The sheet, the dots with inputs and the lanes after the dots L. -/
structure Midway (c : Scene) (p : Page) (l : Load) (s : Sheet) (v : alloc.vec.Vec (Dot × Usize)) (sh : firm.account.rows.Shorts)
    (L : List ((ℕ × ℕ × ℕ) × Dot)) (x : Joins × Making) : Prop where
  sheet : IsSheet s { p with book := x.2.book }
  inner : IsInner v x.2
  row : Waits sh.row.val l.count (Free c l L)
  later : AreJoins sh.later.val x.1 ∧ x.1.length ≤ L.length
  joins : ∀ y ∈ x.1, y.2.2.1 + y.2.1 ≤ x.2.book.shorts ∧ ∃ z ∈ L, c.Shared l z.1.1 z.2 ∧ y.1 = z.1.2.2 ∧ y.2.1 = (step c.P z.1.1).count.val
variable (W : Words64) (h : Carries c st l) (ha : IsLoad a l) (hp : c.P.terms = p.terms ∧ c.j = p.j) (hr : l.ring = .Short) (x : Slice U32) (hx : Shorts x.val lin)
  (hl : lin.length = l.count)
include W h ha hp hr hx hl
theorem dot_spec (t : Usize × Usize × Usize) (ht : (t.1.val, t.2.1.val, t.2.2.val) ∈ l.places c.P) {v sh L y} (M : Midway c p l s v sh L y) (few : L.length < cap)
    (b : entries (dotsOf c l lin (dotsIn c [(t.1.val, t.2.1.val, t.2.2.val)]) y).2.book < 2 ^ 30) : Sheet.dot s (c.P, st) (a, t) x v sh ⦃ s' v' sh' =>
      Midway c p l s' v' sh' (L ++ dotsIn c [(t.1.val, t.2.1.val, t.2.2.val)]) (dotsOf c l lin (dotsIn c [(t.1.val, t.2.1.val, t.2.2.val)]) y) ⦄ := by
  obtain ⟨q, sl, at'⟩ := t
  obtain ⟨k1, k2, k3, k4⟩ := h.places _ ht
  obtain ⟨-, -, -, -, -, -, -, -, dot, inner, -⟩ := h.plan.laid.toFramed.steps _ k1
  have R := (h.plan.ruled k1).2
  simp only [hr, reduceCtorEq, exists_false, or_self, if_false] at k1 k2 k3 k4 dot inner R
  have := cap_eq
  have := umax W
  simp only [Sheet.dot, uncurry_apply_pair, dotsIn, List.filterMap_cons, List.filterMap_nil] at b ⊢
  step with step_at (P := c.P) q k1 as ⟨u, eu⟩
  subst eu
  step with factor_spec h ha ⟨M.sheet.fixed.1.trans hp.1.symm, M.sheet.fixed.2.1.trans hp.2.symm⟩ (.inr (.inr hr)) sl k3 as ⟨f, hf⟩
  replace hf : IsS f (c.factor l sl.val).s := by rw [hr] at hf; exact hf
  cases e : (step c.P q.val).dot with
  | none => simpa [dotsOf] using M
  | some d =>
    obtain ⟨⟨-, d1, d2, -, d3⟩, d4, -⟩ := dot d e
    have hd : OnShorts c d := ⟨d1, by simpa [k2] using d2, List.forall_mem_cons.2 ⟨⟨d3.1, d3.2.1.trans k2⟩,
      List.forall_mem_singleton.2 ⟨(R.right d e).1, (R.right d e).2.trans k2⟩⟩⟩
    simp only [e, Option.map_some, dotsOf, List.foldl_cons, List.foldl_nil, dotOf] at b ⊢
    have own (no : ¬ c.Shared l q.val d) : (do
        let i ← fp.inverse f
        let (r, back) ← lift (alloc.vec.Vec.deref_mut sh.row)
        let (part, r1) ← firm.account.rows.split x at' (step c.P q.val).count i r
        let (reads, s1, v1) ← Sheet.reads s st (step c.P q.val).inner v
        let s2 ← Sheet.grid s1 st d part (none, reads)
        ok (s2, v1, ({ sh with row := back r1 } : firm.account.rows.Shorts))) ⦃ s' v' sh' => Midway c p l s' v' sh' (L ++ [((q.val, sl.val, at'.val), d)])
          (y.1 ++ [], withGrid (innerOf c (step c.P q.val).inner y.2).2 (c.grid d (((lin.drop at'.val).take (step c.P q.val).count.val).map
            (· * Ring.inverse (c.factor l sl.val).s)) none (innerOf c (step c.P q.val).inner y.2).1)) ⦄ := by
      rw [if_neg no] at b
      have up := later_reads c (step c.P q.val).inner y.2
      step with fp.inverse_spec' f hf as ⟨i, hi⟩
      simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
      step with split_spec x hx at' (step c.P q.val).count i hi sh.row.slice (hl ▸ M.row) (by omega) as ⟨part, r1, p1, p2⟩
      rw [← Ring.inverse_eq_inv'] at p1
      have reads : Sheet.reads s st (step c.P q.val).inner v ⦃ o s' v' => o.map (·.val) = (innerOf c (step c.P q.val).inner y.2).1 ∧
          IsSheet s' { p with book := (innerOf c (step c.P q.val).inner y.2).2.book } ∧ IsInner v' (innerOf c (step c.P q.val).inner y.2).2 ∧
          ∀ n ∈ o, n.val + d.cols.val * d.inner.val * d.outer.val ≤ (innerOf c (step c.P q.val).inner y.2).2.book.shorts ⦄ := by
        have b := (later_grid ..).1.trans_lt b
        cases ei : (step c.P q.val).inner with
        | none => exact (spec_ok _).2 ⟨rfl, M.sheet, M.inner, nofun⟩
        | some g =>
          obtain ⟨-, -, ⟨-, g1, g2, -, g3⟩, g4⟩ := inner g ei
          simp only [Sheet.reads, ei] at b ⊢
          step with inputs_spec W h ⟨g1, by simpa using g2, List.forall_mem_cons.2 ⟨⟨g3.1, g3.2.1⟩, List.forall_mem_singleton.2 ⟨g4.1, g4.2.1⟩⟩⟩ M.sheet M.inner b
            as ⟨n, s1, v1, n1, n2, n3, n4⟩
          exact ⟨congrArg some n1, n2, n3, by rw [(R.sizes d e g ei).2]; rintro _ ⟨⟩; exact n4⟩
      step with reads as ⟨o, s1, v1, o1, o2, o3, o4⟩
      step with grid_spec W h hd o2 part p1 none o as ⟨G, s2, e2, hG⟩
      subst e2
      rw [o1] at hG
      refine ⟨sheet_grid o2 hG o2.book.1.shorts.1 le_rfl (grid_ok hd (by simp; omega) nofun fun n hn => ?_) b, ⟨o3.1, o3.2.1, by simp [withGrid]; have := o3.2.2; omega⟩,
        ⟨p2.1.trans hl, fun i hi => (p2.2 i (by omega)).trans (by simp [Free, or_imp, forall_and, no])⟩, ⟨by simpa using M.later.1, by simp; have := M.later.2; omega⟩,
        fun z hz => ⟨(M.joins z (by simpa using hz)).1.trans up.2.2.2.2.2, (M.joins z (by simpa using hz)).2.imp fun _ k => ⟨List.mem_append_left _ k.1, k.2⟩⟩⟩
      obtain ⟨n', e1, rfl⟩ := Option.map_eq_some_iff.1 (o1.trans hn)
      exact o4 _ e1
    by_cases c1 : (step c.P q.val).inner.isNone = true
    swap
    · have no : ¬ c.Shared l q.val d := fun k => c1 (by simp [k.1])
      erw [if_neg c1]
      simpa only [if_neg no] using own no
    erw [if_pos c1]
    have c1 : (step c.P q.val).inner = none := by simpa using c1
    have two : a.ask.slots.2.val = l.slots.2 := by rw [ha.2]
    generalize a.ask.slots = σ at two ⊢
    obtain ⟨_, σ⟩ := σ
    simp only [uncurry_apply_pair]
    step with read_by_spec as ⟨o, ho⟩
    have iff : o = true ↔ c.Shared l q.val d := by simp [ho, Scene.Shared, c1, ← two, nums.1]
    by_cases c2 : o = true
    swap
    · simpa only [if_neg (mt iff.2 c2), if_neg c2] using own (mt iff.2 c2)
    have yes := iff.1 c2
    simp only [if_pos yes, if_pos c2] at b ⊢
    step with inputs_spec W h hd M.sheet M.inner b as ⟨n, s1, v1, n1, n2, n3, n4⟩
    step with alloc.vec.Vec.push_spec sh.later _ (by rw [M.later.1.length_eq]; have := M.later.2; omega) as ⟨u, hu⟩
    refine ⟨n2, n3, ⟨M.row.1, fun i hi => (M.row.2 i hi).trans (by simp [Free, or_imp, forall_and, yes])⟩,
      ⟨hu ▸ List.rel_append M.later.1 (.cons ⟨rfl, rfl, n1, hf⟩ .nil), by simpa using M.later.2⟩, fun z hz => (List.mem_append.1 hz).elim (fun m =>
        ⟨(M.joins z m).1.trans (later_inputs ..).2.2.2.2.2, (M.joins z m).2.imp fun _ k => ⟨List.mem_append_left _ k.1, k.2⟩⟩) fun m => ?_⟩
    obtain rfl := List.mem_singleton.1 m
    exact ⟨by rw [← n1, d4]; exact n4, _, List.mem_append_right _ (List.mem_singleton_self _), yes, rfl, rfl⟩
theorem dots_spec (u : Slice (Usize × Usize × Usize)) (hu : triples u.val = l.places c.P) {v sh} (M : Midway c p l s v sh [] ([], w))
    (b : entries (dotsOf c l lin (dotsIn c (l.places c.P)) ([], w)).2.book < 2 ^ 30) : Sheet.dots s (c.P, st) (a, u) x v sh ⦃ s' v' sh' =>
      Midway c p l s' v' sh' (dotsIn c (l.places c.P)) (dotsOf c l lin (dotsIn c (l.places c.P)) ([], w)) ⦄ := by
  simp only [Sheet.dots, Sheet.dots_loop, uncurry_apply_pair]
  refine index_loop _ (fun k (z : Sheet × alloc.vec.Vec (Dot × Usize) × firm.account.rows.Shorts) => Midway c p l z.1 z.2.1 z.2.2
    (dotsIn c ((l.places c.P).take k)) (dotsOf c l lin (dotsIn c ((l.places c.P).take k)) ([], w))) _ _ _ _ (by simp) M ?_ ?_
  · rintro k it it' ⟨s1, v1, sh1⟩ hk e M1
    have hk : k.val < u.val.length := by simpa using hk
    rw [← List.take_append_drop (k.val + 1) (l.places c.P), dotsIn, List.filterMap_append, dotsOf, List.foldl_append] at b
    have b := (later_dots ..).1.trans_lt b
    simp only [Sheet.dots_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at u k hk, spot_next hu hk, List.filterMap_append, List.foldl_append] at b ⊢
    step with dot_spec W h ha hp hr x hx hl _ (spot_mem hu hk) M1 ((List.length_filterMap_le ..).trans_lt ((List.length_take_le' ..).trans_lt h.count.2.2)) b
      as ⟨s2, v2, sh2, M2⟩
    exact ⟨_, rfl, by simpa only [dotsIn, dotsOf, List.filterMap_append, List.foldl_append] using M2⟩
  · rintro it it' ⟨s1, v1, sh1⟩ e M1
    simp only [Sheet.dots_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [← hu])] at M1⟩
omit W ha hp hr hx hl in
/-- The lanes of a dot with inputs keep their rows. -/
theorem shared_free {z} (hz : z ∈ dotsIn c (l.places c.P)) (yes : c.Shared l z.1.1 z.2) {i} (hi : i < (step c.P z.1.1).count.val) :
    Free c l (dotsIn c (l.places c.P)) (z.1.2.2 + i) := fun y hy => by
  have mem {y} (hy : y ∈ dotsIn c (l.places c.P)) : y.1 ∈ l.places c.P ∧ (step c.P y.1.1).dot = some y.2 := by
    obtain ⟨e, m, k⟩ := List.mem_filterMap.1 hy
    obtain ⟨d, k', rfl⟩ := Option.map_eq_some_iff.1 k
    exact ⟨m, k'⟩
  by_cases one : l.slots.2 ≤ 1
  · by_cases e : y.1 = z.1
    · exact .inl (by rwa [e, Option.some.inj ((mem hy).2.symm.trans (e ▸ (mem hz).2))])
    · obtain ⟨j, hj, e1⟩ := List.getElem_of_mem (mem hy).1
      obtain ⟨k, hk, e2⟩ := List.getElem_of_mem (mem hz).1
      have ap := List.pairwise_iff_getElem.1 (h.apart one)
      rcases lt_trichotomy j k with lt | rfl | lt
      · have := ap j k hj hk lt; rw [e1, e2] at this; omega
      · exact absurd (e1.symm.trans e2) e
      · have := ap k j hk hj lt; rw [e1, e2] at this; omega
  · refine .inl ⟨Option.eq_none_iff_forall_not_mem.2 fun g hg => ?_, .inl (by omega)⟩
    simpa [((h.plan.ruled (h.places _ (mem hy).1).1).2.sizes _ (mem hy).2 g hg).1] using h.many (by omega) _ (mem hy).1

end Refine.SeedEngineFirm.Proof.Sheet.Run
