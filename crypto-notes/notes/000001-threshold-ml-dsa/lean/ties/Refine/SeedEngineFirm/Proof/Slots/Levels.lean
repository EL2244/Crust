import Refine.SeedEngineFirm.Proof.Slots.Values
import Refine.SeedEngineFirm.Proof.Slots.Fold
import Refine.SeedEngineFirm.Proof.Loops
/-! # The levels over all slots -/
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

theorem sum_mapIdx {α : Type} (l : List α) (f : ℕ → α → R) : (l.mapIdx f).sum = ∑ k ∈ range l.length, l[k]?.elim 0 (f k) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.mapIdx_concat, List.sum_append, ih, List.length_append, List.length_singleton, sum_range_succ]
    simp only [List.sum_singleton, List.getElem?_concat_length, Option.elim_some, add_left_inj]
    exact sum_congr rfl fun k hk => by rw [List.getElem?_append_left (mem_range.1 hk)]
theorem Sides.length {l σ} {u : List (check.Side T)} (h : Sides C P t l u σ) : σ.length = P.terms.slots.val := h.2.1.length_eq ▸ h.1
theorem Sides.at {l σ} {u : List (check.Side T)} (h : Sides C P t l u σ) {k : ℕ} (hk : k < u.length) :
    ∃ p, σ[k]? = some p ∧ Side C P t l u[k] p :=
  have : k < σ.length := h.2.1.length_eq ▸ hk
  ⟨σ[k], List.getElem?_eq_getElem this, (List.forall₂_iff_get.1 h.2.1).2 k hk this⟩
/-- A slot with no entry has no group. -/
theorem Side.bare {l c p} (h : Side C P t l c p) (e : c.x.val = []) (y) : c.groups.entries.val = [] ∧ c.first.val = [] ∧ c.y.val = [] ∧
    (p y).xs = [] ∧ (p y).ys = [] ∧ (p y).xw = [] ∧ (p y).yw = [] := by
  have k : c.groups.entries.val = [] := by by_contra k; exact (h.grouped.2.2.1 k).2 e
  have f : c.first.val = [] := List.eq_nil_of_length_eq_zero (by simpa [k] using h.first)
  have ey : c.y.val = [] := List.eq_nil_of_length_eq_zero (by rw [← h.lengths.1, e]; rfl)
  obtain ⟨a, b⟩ := (h.parts y).1 f
  obtain ⟨a', b', -⟩ := h.main y
  exact ⟨k, f, ey, by simp [a, leftLanes, k], by simp [b, rightLanes, k], by simp [a', e], by simp [b', ey]⟩
theorem Side.flat {l c p} (h : Side C P t l c p) (k : c.groups.entries.val = []) (y y') : p y = p y' := by
  have f : c.first.val = [] := List.eq_nil_of_length_eq_zero (by simpa [k] using h.first)
  obtain ⟨a, b⟩ := (h.parts y).1 f
  obtain ⟨a', b'⟩ := (h.parts y').1 f
  obtain ⟨d, e, g, -⟩ := h.main y
  obtain ⟨d', e', g', -⟩ := h.main y'
  simp only [leftLanes, rightLanes, k, List.flatMap_nil] at a b a' b'
  cases hy : p y; cases hy' : p y'
  simp_all
theorem values_nil {p : Parts R} (h1 : p.xs = []) (h2 : p.xw = []) (b m : ℕ) : (p.values C.toChecks b).getD m 0 = 0 := by
  rw [Parts.values, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (List.range' 1 (2 * b - 2))[m]? <;> simp [part_at, both, cross, h1, h2]
theorem values_length (p : Parts R) (b : ℕ) : (p.values C.toChecks b).length = 2 * b - 2 := by simp [Parts.values]

theorem values_spec (W : Words64) {I : check.slots.Weighed T} (L : Weighs C P I) (ht : TestOk C P t) (hs : Stands P s x) {l σ}
    {c : Slice (check.Side T)} (hc : Sides C P t l c.val σ) (hl : l < t.blocks.val.length) (hg : GroupsThere P t x l) (b me : Usize)
    (hb : b.val = blocks t l) (hm : me.val < P.terms.n.val) {a}
    (ha : Is C.good C.el a (Ring.inverse (C.weight P.terms P.parties.wide.val me.val 0))) :
    check.slots.values I c P s b me a ⦃ r => Are C.good C.el r.val (values C P t σ x l me.val) ⦄ := by
  obtain ⟨b2, b8⟩ := hb ▸ ht.at hl
  have h := L.whole
  obtain ⟨z, hz, zero⟩ := h.zero
  let G (k m : ℕ) : R := σ[k]?.elim 0 fun p => ((p x.points).values C.toChecks b.val).getD m 0 *
    (C.weight P.terms P.parties.wide.val me.val k * Ring.inverse (C.weight P.terms P.parties.wide.val me.val 0))
  unfold check.slots.values check.slots.values_loop0
  simp only [hz, bind_tc_ok]
  refine spec_bind (mul_ok W _ b (by simp; omega)) fun i ei => spec_bind (Usize.sub_spec (by simp at ei ⊢; omega)) fun n en => ?_
  have en : n.val = 2 * b.val - 2 := by simp at ei en; omega
  refine spec_bind (fromElem_spec _ z (h.clone z) n) fun out eo => ?_
  refine index_loop _ (fun k (o : alloc.vec.Vec T) => Tally C.good C.el o.val n.val fun m => ∑ j ∈ range k, G j m) _ _ _ _ (by simp)
    ⟨by simp [eo], eo ▸ (are_replicate zero _).1, fun m hm => by simp [eo, zero.2]⟩ ?_ ?_
  · intro k it it' o hk e ho
    have hk : k.val < c.val.length := by simpa using hk
    obtain ⟨p, ep, hp⟩ := hc.at hk
    simp only [check.slots.values_loop0.body, e, bind_tc_ok]
    step as ⟨d, ed⟩
    subst ed
    simp only [alloc.vec.Vec.is_empty, bind_tc_ok]
    split
    · next e0 =>
      obtain ⟨-, -, -, xs, -, xw, -⟩ := hp.bare (by simpa using e0) x.points
      exact (spec_ok _).2 ⟨_, rfl, ho.congr fun m _ => by simp [sum_range_succ, G, ep, -List.getD_eq_getElem?_getD, values_nil xs xw]⟩
    step as ⟨d, ed⟩
    subst ed
    refine spec_bind (side_values W L.toLaws ht hs hp hl hg b hb) fun part hpart => ?_
    refine spec_bind (L.weight _ me k ht.plan.1 ht.plan.2.2.1 hm (hc.1 ▸ hk)) fun w hw => ?_
    have lp : part.val.length = n.val := by rw [hpart.length, values_length, en]
    unfold check.slots.values_loop0_loop0
    refine spec_bind (index_loop _ (fun i (o : alloc.vec.Vec T) => Tally C.good C.el o.val n.val fun m =>
      ∑ j ∈ range k.val, G j m + if m < i then G k.val m else 0) (fun o => Tally C.good C.el o.val n.val fun m => ∑ j ∈ range (k.val + 1), G j m)
      _ _ _ (by simp) (by simpa using ho) ?_ ?_) fun o' ho' => spec_bind (h.wipe_vec _) fun _ _ => (spec_ok _).2 ⟨_, rfl, ho'⟩
    · intro m it it' u hm' e hu
      have hm' : m.val < n.val := by simpa [ho.1] using hm'
      have lu := hu.1
      simp only [check.slots.values_loop0_loop0.body, e, bind_tc_ok]
      step as ⟨y, ey⟩
      refine spec_bind (vec_is hpart m (by omega)) fun y1 h1 => spec_bind (h.times' hw ha) fun y2 h2 => spec_bind (h.times' h1 h2) fun y3 h3 => ?_
      refine spec_bind (h.plus' (ey ▸ hu.get (by omega)) h3) fun y4 h4 => ?_
      step as ⟨_, back, _, eb⟩
      refine ⟨_, rfl, ?_⟩
      rw [eb, alloc.vec.Vec.set_val_eq]
      refine (hu.set (z := G k.val m.val) (by simpa [G, ep] using h4)).congr fun j _ => ?_
      by_cases e1 : m.val = j
      · subst e1; simp
      · have : (j < m.val + 1) = (j < m.val) := propext (by omega)
        simp [e1, this]
    · intro it it' u e hu
      simp only [check.slots.values_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hu.congr fun m hm' => by rw [sum_range_succ, if_pos (by simpa [ho.1] using hm')]⟩
  · intro it it' o e ho
    simp only [check.slots.values_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ho.2.1, ext_getD (by simp [values, ho.1, en, hb]) fun m hm' => ?_⟩
    have hm' : m < n.val := by simpa [ho.1] using hm'
    rw [ho.2.2 m hm', values, getD_range_map, if_pos (by omega), sum_mapIdx, hc.length, ← hb]
    simp [G, hc.1]

theorem next_kept (p : Parts R) (b : ℕ) (apart : Bool) {y y' : List R} (h : ∀ m, y.getD m 0 = y'.getD m 0) (z : R) :
    p.next C.toChecks b apart y z = p.next C.toChecks b apart y' z := by
  cases apart <;> simp only [next_apart, next_joined, nextZ, h]
theorem next_flat {p : Parts R} (h1 : p.xs = []) (h2 : p.ys = []) {b : ℕ} (hb : 0 < b) (y : List R) (z : R) :
    p.next C.toChecks b true y z = p.next C.toChecks b false y z := by
  simp [next_apart, next_joined, Parts.near, h1, h2, upto_zero hb, blend]
theorem fold_one_spec (W : Words64) {B : check.Big T} (L : Laws C P B) (ht : TestOk C P t) (hs : Stands P s x) {l c p} (hc : Side C P t l c p)
    (hl : l < t.blocks.val.length) (hg : GroupsThere P t x l) (wait : Bool) (hw : wait = (t.split && l == 0) ∨ c.groups.entries.val = [])
    {kept : Slice T} {y} (hk : Are C.good C.el kept.val y) (lk : kept.val.length = 2 * blocks t l - 2) {coin z} (hz : Is C.good C.el coin z)
    (nm : ¬ Meets C.nodes z) : check.slots.fold_one B c P s wait kept coin ⦃ c' => (c.x.val ≠ [] → c'.x.val ≠ []) ∧
      (c.groups.entries.val = [] → c'.groups.entries.val = [] ∧ c'.x.val.length ≤ c.x.val.length) ∧ Side C P t (l + 1) c' fun now =>
        (p (if (t.split && l == 0) then now else x.points)).next C.toChecks (blocks t l) (t.split && l == 0) y z ⦄ := by
  obtain ⟨b2, -⟩ := ht.at hl
  obtain ⟨o, ho, zero⟩ := L.whole.zero
  have flat : c.groups.entries.val = [] → (fun now => (p (if (t.split && l == 0) then now else x.points)).next C.toChecks (blocks t l)
      (t.split && l == 0) y z) = fun _ => (p x.points).next C.toChecks (blocks t l) false y z := fun e => funext fun now => by
    have f : c.first.val = [] := List.eq_nil_of_length_eq_zero (by simpa [e] using hc.first)
    obtain ⟨a, b⟩ := (hc.parts x.points).1 f
    rw [hc.flat e _ x.points]
    cases (t.split && l == 0)
    exacts [rfl, next_flat (by simp [a, leftLanes, e]) (by simp [b, rightLanes, e]) (by omega) ..]
  have gone : ∀ {c' q}, Side C P t (l + 1) c' q → (∀ now, (q now).xs = []) → c'.groups.entries.val = [] := fun {c' q} h e => by
    by_contra k
    have n := h.near L.pack.2.1 x.points 1
    have l1 : 0 < c'.groups.entries.val.length := List.length_pos_iff.2 k
    have l2 := upto_pos l1 (show 0 < 8 by omega)
    rw [Parts.near, e, List.length_nil, Nat.zero_div, upto_one, upto_one, mul_zero, h.grouped.1] at n
    exact absurd n (Nat.mul_pos L.pack.2.1 (by split <;> assumption)).ne
  unfold check.slots.fold_one
  simp only [alloc.vec.Vec.is_empty, ho, bind_tc_ok]
  split
  · next e0 =>
    have e0 : c.x.val = [] := by simpa using e0
    obtain ⟨k, f, ey, xs, ys, xw, yw⟩ := hc.bare e0 x.points
    step as ⟨u, eu⟩
    step as ⟨v, ev⟩
    have h' : Side C P t l { c with x := u, y := v } fun _ => { p x.points with xw := [0], yw := [0] } :=
      joined_side hc.grouped.1 k hc.goods.2.2.2.2 f hc.lengths.2.2 (by simpa [eu, e0] using are_nil.push zero)
        (by simpa [ev, ey] using are_nil.push zero) ⟨hc.goods.1, (hc.main _).2.2.1.symm⟩ xs ys rfl (by simp)
    refine spec_bind (side_fold W L ht hs h' hl hg (by simp [eu]) false (by simp [k]) hk lk hz nm) ?_
    rintro ⟨_, d⟩ ⟨-, -, -, hd⟩
    have kd := gone hd fun _ => by simp [next_joined]
    simp only [alloc.vec.Vec.clear, bind_tc_ok]
    refine (spec_ok _).2 ⟨fun h => absurd e0 h, fun _ => ⟨kd, by simp⟩, flat k ▸ joined_side hd.grouped.1 kd hd.goods.2.2.2.2
      (List.eq_nil_of_length_eq_zero (by simpa [kd] using hd.first)) hd.lengths.2.2 ?_ ?_ ⟨hd.goods.1, ?_⟩ ?_ ?_ ?_ ?_⟩
    all_goals first | exact ((hd.main x.points).2.2.1.symm.trans (by simp [next_joined])) |
      simp [next_joined, Parts.near, Parts.far, xs, ys, xw, yw, upto_zero (show 0 < blocks t l by omega), blend, are_nil]
  next e0 =>
  have e0 : c.x.val ≠ [] := by simpa using e0
  refine spec_bind (side_fold W L ht hs hc hl hg e0 _ ?_ hk lk hz nm) ?_
  · rcases hw with rfl | k <;> simp [*, and_assoc]
  rintro ⟨_, d⟩ ⟨-, d0, ld, hd⟩
  by_cases k : c.groups.entries.val = []
  · simp only [k, List.isEmpty_nil, Bool.and_false, not_true_eq_false, decide_false, Bool.false_eq_true, if_false] at hd
    exact (spec_ok _).2 ⟨fun _ => d0, fun _ => ⟨gone hd fun _ => by simp [next_joined], ld k⟩, flat k ▸ hd⟩
  · obtain rfl := hw.resolve_right k
    refine (spec_ok _).2 ⟨fun _ => d0, fun e => absurd e k, ?_⟩
    simpa [k] using hd

theorem fold_spec (W : Words64) {B : check.Big T} (L : Laws C P B) (ht : TestOk C P t) (hs : Stands P s x) {l σ} {c : Slice (check.Side T)}
    (hc : Sides C P t l c.val σ) (hl : l < t.blocks.val.length) (hg : GroupsThere P t x l) (wait : Bool)
    (hw : wait = (t.split && l == 0) ∨ ∀ d ∈ c.val, d.groups.entries.val = []) {kept : Slice T} {y} (hk : Are C.good C.el kept.val y)
    (lk : kept.val.length = 2 * blocks t l - 2) {coin z} (hz : Is C.good C.el coin z) :
    check.slots.fold B c P s wait kept coin ⦃ r c' => if Meets C.nodes z then r = false ∧ c' = c else r = true ∧
      Sides C P t (l + 1) c'.val (next C σ x (blocks t l) (t.split && l == 0) y z) ∧
      ∀ n, (∀ d ∈ c.val, d.groups.entries.val = [] ∧ d.x.val.length < n) → ∀ d ∈ c'.val, d.groups.entries.val = [] ∧ d.x.val.length < n ⦄ := by
  obtain ⟨o, ho, zero⟩ := L.whole.zero
  unfold check.slots.fold check.slots.fold_loop
  simp only [ho, bind_tc_ok]
  refine spec_bind (fromElem_spec _ o (L.whole.clone o) _) fun none en => spec_bind (L.whole.is_node coin hz.1) fun b eb => ?_
  rw [hz.2] at eb
  split
  · next k => exact (spec_ok _).2 (by simp [eb.1 k])
  next k =>
  have nm : ¬ Meets C.nodes z := fun m => k (eb.2 m)
  let Q (j : ℕ) (d : check.Side T) : Prop := ∀ (h : j < c.val.length) p, σ[j]? = some p → (c.val[j].x.val ≠ [] → d.x.val ≠ []) ∧
    (c.val[j].groups.entries.val = [] → d.groups.entries.val = [] ∧ d.x.val.length ≤ c.val[j].x.val.length) ∧ Side C P t (l + 1) d fun now =>
      (p (if (t.split && l == 0) then now else x.points)).next C.toChecks (blocks t l) (t.split && l == 0) (if j = 0 then y else []) z
  refine spec_bind (index_loop _ (fun k (u : Slice (check.Side T)) => u.val.length = c.val.length ∧
    (∀ j < k, ∀ d, u.val[j]? = some d → Q j d) ∧ ∀ j, k ≤ j → u.val[j]? = c.val[j]?)
    (fun u => u.val.length = c.val.length ∧ ∀ j d, u.val[j]? = some d → Q j d) _ _ _ (by simp) ⟨rfl, by simp, fun _ _ => rfl⟩ ?_ ?_) ?_
  · rintro k it it' u hk' e ⟨lu, h1, h2⟩
    have hk' : k.val < c.val.length := by simpa using hk'
    obtain ⟨p, ep, hp⟩ := hc.at hk'
    simp only [check.slots.fold_loop.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun r : Slice T => r.val.length = kept.val.length ∧ ∃ y', Are C.good C.el r.val y' ∧
      ∀ m, y'.getD m 0 = (if k.val = 0 then y else []).getD m 0) ?_ ?_
    · split
      · next e0 => exact (spec_ok _).2 ⟨rfl, y, hk, by simp [e0]⟩
      · next e0 =>
        have : k.val ≠ 0 := fun h => e0 (by scalar_tac)
        exact (spec_ok _).2 ⟨(congrArg List.length en).trans (by simp), _, en ▸ are_replicate zero _, fun m => by rw [getD_zeros]; simp [this]⟩
    rintro kept' ⟨lk', y', hy', ey'⟩
    step as ⟨d, back, ed, eb'⟩
    have ed : d = c.val[k.val] := by
      have := h2 k.val le_rfl
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hk'] at this
      rw [ed]; simpa using this
    subst ed
    refine spec_bind (fold_one_spec W L ht hs hp hl hg wait (hw.imp_right fun h => h _ (List.getElem_mem _)) hy' (lk'.trans lk) hz nm) fun d' hd' => ?_
    refine (spec_ok _).2 ⟨_, rfl, by simp [eb', lu], fun j hj d ed => ?_, fun j hj => by simp [eb', List.getElem?_set_ne (show k.val ≠ j by omega), h2 j (by omega)]⟩
    rw [eb', Slice.set_val_eq] at ed
    by_cases e1 : k.val = j
    · subst e1
      obtain rfl : d' = d := by simpa [List.getElem?_set_self (show k.val < u.val.length by omega)] using ed
      intro _ q eq
      obtain rfl : p = q := by simpa [ep] using eq
      simpa only [next_kept _ _ _ ey'] using hd'
    · exact h1 j (by omega) d (by rwa [List.getElem?_set_ne e1] at ed)
  · rintro it it' u e ⟨lu, h1, -⟩
    simp only [check.slots.fold_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lu, fun j d ed => h1 j (by have := (List.getElem?_eq_some_iff.1 ed).1; simp; omega) d ed⟩
  rintro u ⟨lu, hu⟩
  have sl := hc.length
  have cl := hc.1
  refine (spec_ok _).2 ?_
  simp only [if_neg nm]
  refine ⟨rfl, ⟨lu.trans cl, List.forall₂_iff_get.2 ⟨by simp [next]; omega, fun j h1 h2 => ?_⟩, fun a m d ed => ?_⟩, fun n hn d m => ?_⟩
  · have hj : j < σ.length := by omega
    simpa [next] using (hu j _ (List.getElem?_eq_getElem h1) (by omega) _ (List.getElem?_eq_getElem hj)).2.2
  · have hj := (ht.lasts.2.2.2 a m).1
    exact (hu _ d ed (by omega) _ (List.getElem?_eq_getElem (by omega))).1 (hc.2.2 a m _ (List.getElem?_eq_getElem _))
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
    have a := hn _ (List.getElem_mem (show j < c.val.length by omega))
    have := (hu j _ (List.getElem?_eq_getElem hj) (by omega) _ (List.getElem?_eq_getElem (by omega))).2.1 a.1
    exact ⟨this.1, this.2.trans_lt a.2⟩

end Refine.SeedEngineFirm.Slots
