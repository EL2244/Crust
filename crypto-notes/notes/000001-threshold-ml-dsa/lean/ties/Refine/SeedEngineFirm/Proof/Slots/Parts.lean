import Refine.SeedEngineFirm.Proof.Slots.Weights
import Refine.SeedEngineFirm.Proof.Slots.Steps
/-! # What one line adds to the claim of a slot -/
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

/-- The groups g name products of the test, and give the lanes a and b. -/
structure Held (C : Field R T) (P : Plan) (t : Test) (g : check.Groups T) (a b : (ℕ → Vec) → List R) : Prop where
  weights : (∀ w ∈ g.weights.val, C.good w) ∧ g.weights.val.length = g.entries.val.length
  named : ∀ e ∈ g.entries.val, HasGroup C P t e.left.val e.group.val ∧ HasGroup C P t e.right.val e.group.val ∧
    (node P e.left.val).count = (node P e.right.val).count ∧ e.weight.val < g.weights.val.length
  lanes : ∀ now, leftLanes C.toChecks C.el g now = a now ∧ rightLanes C.toChecks g now = b now
/-- c holds the groups of the lines G, the entries X and Y and the value z, in at most n cells. -/
structure Part (C : Field R T) (P : Plan) (t : Test) (c : check.Side T) (G : List (Line × List R)) (X Y : List R) (z : R) (n : ℕ) : Prop where
  values : Are C.good C.el c.x.val X ∧ Are C.good C.el c.y.val Y ∧ Is C.good C.el c.z z
  rest : c.first.val = [] ∧ c.others.val = [] ∧ X.length = Y.length ∧ c.x.val.length + c.groups.entries.val.length ≤ n
  held : Held C P t c.groups (fun now => G.flatMap fun l => lefts (C.on l.1) now l) fun now => G.flatMap fun l => rights (C.on l.1) now l
  size : c.groups.size.val = upto c.groups.entries.val.length 8 ∧ (c.groups.entries.val ≠ [] ↔ ∃ l ∈ G, l.1.form.products.val ≠ [])
theorem Part.with_z {c G X Y z n} (h : Part C P t c G X Y z n) {a y} (ha : Is C.good C.el a y) : Part C P t { c with z := a } G X Y y n :=
  ⟨⟨h.values.1, h.values.2.1, ha⟩, h.rest, h.held, h.size⟩
theorem Part.grow {c G X Y z n} (h : Part C P t c G X Y z n) {u v : alloc.vec.Vec T} {a b m} (hu : Are C.good C.el u.val (X ++ a))
    (hv : Are C.good C.el v.val (Y ++ b)) (e : a.length = b.length) (hm : n + a.length ≤ m) : Part C P t { c with x := u, y := v } G (X ++ a) (Y ++ b) z m :=
  ⟨⟨hu, hv, h.values.2.2⟩, ⟨h.rest.1, h.rest.2.1, by simp [h.rest.2.2.1, e], by
    have := h.rest.2.2.2; have := h.values.1.length; have := hu.length; simp at *; omega⟩, h.held, h.size⟩
theorem Part.mono {c G X Y z n m} (h : Part C P t c G X Y z n) (hm : n ≤ m) : Part C P t c G X Y z m :=
  ⟨h.values, ⟨h.rest.1, h.rest.2.1, h.rest.2.2.1, h.rest.2.2.2.trans hm⟩, h.held, h.size⟩

variable {B : check.Big T}
theorem groups_one (W : Words64) {g a b} (h : Held C P t g a b) {w : Slice T} {y} (hw : Are C.good C.el w.val y) (l r : Wire) (m : Usize)
    (hm : m.val ≤ w.val.length) (hn : g.entries.val.length + m.val < 2 ^ 48) (hl : ∀ j < m.val, HasGroup C P t l.val j ∧ HasGroup C P t r.val j)
    (e : (node P l.val).count = (node P r.val).count) : check.slots.add_groups_loop0_loop0 ⟨0#usize, m⟩ g w l r ⦃ g' =>
      g'.entries.val.length = g.entries.val.length + m.val ∧ Held C P t g'
        (fun now => a now ++ (List.range (C.pack * m.val)).map fun i => y.getD (i / C.pack) 0 * C.basis ^ (i % C.pack) * (C.lanes (now l.val)).getD i 0)
        fun now => b now ++ (List.range (C.pack * m.val)).map fun i => (C.lanes (now r.val)).getD i 0 ⦄ := by
  have := umax W
  unfold check.slots.add_groups_loop0_loop0
  refine index_loop _ (fun k (g' : check.Groups T) => g'.entries.val.length = g.entries.val.length + k ∧ Held C P t g'
    (fun now => a now ++ (List.range (C.pack * k)).map fun i => y.getD (i / C.pack) 0 * C.basis ^ (i % C.pack) * (C.lanes (now l.val)).getD i 0)
    fun now => b now ++ (List.range (C.pack * k)).map fun i => (C.lanes (now r.val)).getD i 0) _ _ _ _ (by simp) ⟨rfl, by simpa using h⟩ ?_ ?_
  · rintro k it it' g' hk e' ⟨lg, hg⟩
    have lw := hg.weights.2
    simp only [check.slots.add_groups_loop0_loop0.body, e', bind_tc_ok]
    step as ⟨v, ev⟩
    refine spec_bind (slice_is hw k (by omega)) fun z hz => ?_
    step as ⟨v1, ev1⟩
    refine ⟨_, rfl, by simp [ev, lg, add_assoc], ⟨fun a m => ?_, by simp [ev, ev1, lw]⟩, fun a m => ?_, fun now => ?_⟩
    · rcases List.mem_append.1 (ev1 ▸ m) with m | m
      exacts [hg.weights.1 a m, List.eq_of_mem_singleton m ▸ hz.1]
    · rcases List.mem_append.1 (ev ▸ m) with m | m
      · obtain ⟨h1, h2, h3, h4⟩ := hg.named a m
        exact ⟨h1, h2, h3, by simp [ev1]; omega⟩
      · obtain rfl := List.eq_of_mem_singleton m
        exact ⟨(hl _ hk).1, (hl _ hk).2, e, by simp [ev1]⟩
    · obtain ⟨e1, e2⟩ := hg.lanes now
      simp only [Nat.mul_succ, List.range_add, List.map_append, ← List.append_assoc, ← e1, ← e2, leftLanes, rightLanes, ev, ev1, List.flatMap_append,
        List.flatMap_singleton, List.map_map]
      refine ⟨congrArg₂ _ (List.flatMap_congr fun a m => ?_) (List.map_congr_left fun i hi => ?_), rfl⟩
      · rw [List.getD_append _ _ _ _ (by simpa using (hg.named a m).2.2.2)]
      · have hi := List.mem_range.1 hi
        simp only [Function.comp, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_add_div (by omega : 0 < C.pack), Nat.div_eq_of_lt hi, add_zero]
        rw [List.getD_append_right _ _ _ _ (by simp)]; simp [hz.2]
  · rintro it it' g' e' hg
    simp only [check.slots.add_groups_loop0_loop0.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hg⟩
theorem add_groups_spec (W : Words64) {g a b} (h : Held C P t g a b) (hs : g.size.val = upto g.entries.val.length 8) {w : Slice T} {y}
    (hw : Are C.good C.el w.val y) (L : Line) (m : Usize) (hm : L.form.products.val ≠ [] → m.val ≤ w.val.length)
    (hn : g.entries.val.length + m.val * L.form.products.val.length < 2 ^ 48) (hl : ∀ p ∈ L.form.products.val,
      (∀ j < m.val, HasGroup C P t p.1.val j ∧ HasGroup C P t p.2.val j) ∧ (node P p.1.val).count = (node P p.2.val).count) :
    check.slots.add_groups B g L w m ⦃ g' => g'.size.val = upto g'.entries.val.length 8 ∧
      g'.entries.val.length = g.entries.val.length + m.val * L.form.products.val.length ∧ Held C P t g'
        (fun now => a now ++ L.form.products.val.flatMap fun p => (List.range (C.pack * m.val)).map fun i =>
          y.getD (i / C.pack) 0 * C.basis ^ (i % C.pack) * (C.lanes (now p.1.val)).getD i 0)
        fun now => b now ++ L.form.products.val.flatMap fun p => (List.range (C.pack * m.val)).map fun i => (C.lanes (now p.2.val)).getD i 0 ⦄ := by
  unfold check.slots.add_groups check.slots.add_groups_loop0
  refine index_loop _ (fun k (g' : check.Groups T) => g'.size.val = upto g'.entries.val.length 8 ∧
    g'.entries.val.length = g.entries.val.length + m.val * k ∧ Held C P t g'
      (fun now => a now ++ (L.form.products.val.take k).flatMap fun p => (List.range (C.pack * m.val)).map fun i =>
        y.getD (i / C.pack) 0 * C.basis ^ (i % C.pack) * (C.lanes (now p.1.val)).getD i 0)
      fun now => b now ++ (L.form.products.val.take k).flatMap fun p => (List.range (C.pack * m.val)).map fun i => (C.lanes (now p.2.val)).getD i 0)
    _ _ _ _ (by simp) ⟨hs, rfl, by simpa using h⟩ ?_ ?_
  · rintro k it it' g' hk e ⟨-, lg, hg⟩
    have hk : k.val < L.form.products.val.length := by simpa using hk
    have le := Nat.mul_le_mul_left m.val (show k.val + 1 ≤ _ from hk)
    rw [Nat.mul_succ] at le
    simp only [check.slots.add_groups_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ k hk) ?_
    rintro ⟨p, q⟩ ep
    obtain ⟨h1, h2⟩ := hl _ (ep ▸ List.getElem_mem hk)
    refine spec_bind (groups_one W hg hw p q m (hm (List.ne_nil_of_length_pos (by omega))) (by omega) h1 h2) fun g1 ⟨l1, hg1⟩ => ?_
    refine spec_bind (core.num.Usize.div_ceil_spec _ _ (by simp)) fun i ei => (spec_ok _).2 ⟨_, rfl, by simpa [upto] using ei,
      by simp only [l1, lg, Nat.mul_succ, add_assoc], ?_⟩
    simp only [List.take_succ_eq_append_getElem hk, ← ep, List.flatMap_append, ← List.append_assoc, List.flatMap_singleton]
    exact ⟨hg1.weights, hg1.named, hg1.lanes⟩
  · rintro it it' g' e hg
    simp only [check.slots.add_groups_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hg⟩

theorem pair_mem {F : Form} {p} (m : p ∈ F.products.val) : p.1.val ∈ formWires F ∧ p.2.val ∈ formWires F := by
  simp only [formWires, List.mem_append, List.mem_flatMap]
  exact ⟨.inl ⟨p, m, by simp⟩, .inl ⟨p, m, by simp⟩⟩
/-- A small line of the test is there. -/
theorem narrow_at (ht : TestOk C P t) (hr : RowsThere P t x) {i} (hi : i ∈ nats t.small.val) : Narrow C P x (line P i) ∧
    ∃ a, (line P i).slot = some a ∧ a.val < P.terms.slots.val := by
  have m : i ∈ order t := List.mem_append_left _ hi
  obtain ⟨-, n, sl⟩ := ht.small i hi
  obtain ⟨a, ea⟩ := Option.ne_none_iff_exists'.1 sl
  obtain ⟨c0, -, -, k⟩ := ht.lines i m
  rw [ea] at k
  obtain ⟨k1, k2, k3, k4, k5⟩ := k
  obtain ⟨r1, r2, r3, r4, -⟩ := hr.2 i m
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun i => (line P i).count.val * ((line P i).form.products.val.length + 1) +
    starLanes P i + Check.joined P i) m)
  have := ht.size
  have := Nat.le_mul_of_pos_right (line P i).count.val (Nat.succ_pos (line P i).form.products.val.length)
  exact ⟨⟨n, ⟨c0, by simp only [Nat.succ_eq_add_one] at *; omega, k2.2.1⟩, ⟨k2, k3, fun w h => r1 w (by simp [h])⟩,
    fun b h => ⟨k4 b h, r2 b h⟩, fun u h => ⟨k5 u h, r3 u h⟩, r4⟩, a, ea, k1⟩
/-- The rows of a small line with no dot, in its slot. -/
def ownRows (C : Field R T) (t : Test) (x : Mem) (stars : Bool) (l : Line × List R) : R := if l.1.dot = none then
  ∑ i ∈ range l.1.count.val, rowWeight (C.on l.1) l i * if InRows t stars l.1 then row (C.on l.1) x l.1 i else plain (C.on l.1) x l.1 i else 0
theorem star_lengths (y : ℕ → Vec) (l : Line × List R) : (starLefts C y l).length = (starRights C.toChecks y l).length := by
  unfold starLefts starRights; cases l.1.form.star <;> simp
theorem own_small_spec (W : Words64) (L : Laws C P B) (ht : TestOk C P t) (hs : Stands P s x) (hr : RowsThere P t x) {i} (hi : i ∈ nats t.small.val)
    {c G X Y z n} (h : Part C P t c G X Y z n) (hn : n < cap) {w : Slice T} {y} (hw : Are C.good C.el w.val y)
    (lw : (line P i).dot = none → upto (line P i).count.val C.pack ≤ w.val.length ∧ Lowered C (line P i) y) (folded stars : Bool)
    (hf : folded = true ↔ t.blocks.val ≠ []) : check.slots.own_small B c (P, s) (line P i) w (folded, stars) ⦃ c' => Part C P t c'
      (G ++ if folded then [(line P i, y)] else []) (X ++ if folded || stars then starLefts C x.points (line P i, y) else [])
      (Y ++ if folded || stars then starRights C.toChecks x.points (line P i, y) else []) (z - ownRows C t x stars (line P i, y))
      (n + ((line P i).count.val * (line P i).form.products.val.length + starLanes P i)) ⦄ := by
  have hc := cap_eq
  obtain ⟨nl, -⟩ := narrow_at ht hr hi
  obtain ⟨⟨pk, epk, vpk⟩, p0, -⟩ := L.pack
  have ok := ht.lines i (List.mem_append_left _ hi)
  have plain' : (line P i).form.star ≠ none ∨ (line P i).form.products.val ≠ [] → (line P i).dot = none := fun k => by
    by_contra d
    obtain ⟨d, e⟩ := Option.ne_none_iff_exists'.1 d
    obtain ⟨-, -, -, k1, k2, -⟩ := ok.2.1 d e
    exact k.elim (· k2) (· k1)
  have fac : ∀ p ∈ (line P i).form.products.val, (∀ j < upto (line P i).count.val C.pack, HasGroup C P t p.1.val j ∧ HasGroup C P t p.2.val j) ∧
      (node P p.1.val).count = (node P p.2.val).count := fun p m => by
    have w1 := nl.form.1.2.2 _ (pair_mem m).1
    have w2 := nl.form.1.2.2 _ (pair_mem m).2
    refine ⟨fun j hj => ?_, UScalar.eq_of_val_eq (w1.2.2.trans w2.2.2.symm)⟩
    have := mul_upto_lt (line P i).count.val p0
    have := Nat.mul_le_mul_left C.pack (show j + 1 ≤ _ from hj)
    rw [Nat.mul_succ] at this
    exact ⟨⟨⟨i, hi, p, m, .inl rfl⟩, w1.1, w1.2.1 ▸ nl.ring, by rw [w1.2.2]; omega⟩, ⟨i, hi, p, m, .inr rfl⟩, w2.1, w2.2.1 ▸ nl.ring, by rw [w2.2.2]; omega⟩
  have sz : (line P i).count.val * (line P i).form.products.val.length < cap := by
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun i => (line P i).count.val * ((line P i).form.products.val.length + 1) +
      starLanes P i + Check.joined P i) (show i ∈ order t from List.mem_append_left _ hi))
    have := ht.size
    simp only [Nat.mul_succ] at *; omega
  have st : starLanes P i = (line P i).form.star.elim 0 fun a => (node P a.2.val).count.val := rfl
  generalize line P i = l at *
  unfold check.slots.own_small
  simp only [uncurry_apply_pair]
  refine spec_bind (Pₘ := fun c1 => Part C P t c1 G X Y (z - ownRows C t x stars (l, y)) n) ?_ fun c1 h1 => ?_
  · split
    · next d =>
      have d : l.dot = none := by simpa using d
      refine spec_bind (Pₘ := fun b => b = true ↔ InRows t stars l) ?_ fun b hb => ?_
      · unfold check.slots.in_rows InRows
        cases folded <;> cases stars <;> cases l.form.star <;> simp_all [alloc.vec.Vec.is_empty]
      refine spec_bind (L.rows s x ht.base hs l w b nl hw.1 (lw d).1 (hw.2 ▸ (lw d).2)) fun r h2 => ?_
      refine spec_bind (L.whole.minus' h.values.2.2 h2) fun r' h3 => (spec_ok _).2 (h.with_z ?_)
      simpa only [ownRows, d, if_true, hw.2, ← hb] using h3
    · next d => exact (spec_ok _).2 (by simpa [ownRows, show l.dot ≠ none by simpa using d] using h)
  have b1 := h1.rest.2.2.2
  have lx := h1.values.1.length
  have ly := h1.values.2.1.length
  have lxy := h1.rest.2.2.1
  refine spec_bind (Pₘ := fun c2 => c2.groups = c1.groups ∧ Part C P t c2 G (X ++ if folded || stars then starLefts C x.points (l, y) else [])
    (Y ++ if folded || stars then starRights C.toChecks x.points (l, y) else []) (z - ownRows C t x stars (l, y)) (n + starLanes P i)) ?_ ?_
  · split
    · refine spec_bind (L.starred s x ht.base hs l w c1.x c1.y nl hw.1 (fun k => (lw (plain' (.inl k))).1) (by omega) (by omega)) ?_
      rintro ⟨u, v⟩ ⟨hu, hv, lu⟩
      rw [hw.2] at hu hv
      have := (hu.are h1.values.1).length
      exact (spec_ok _).2 ⟨rfl, h1.grow (hu.are h1.values.1) (hv.are h1.values.2.1) (star_lengths ..) (by simp at this lu; omega)⟩
    · exact (spec_ok _).2 ⟨rfl, by simpa using h1.mono (by omega)⟩
  rintro c2 ⟨eg, h2⟩
  have b2 := h2.rest.2.2.2
  have up := Nat.mul_le_mul_right l.form.products.val.length (upto_le l.count.val p0)
  split
  · next k =>
    simp only [epk, bind_tc_ok]
    refine spec_bind (core.num.Usize.div_ceil_spec _ pk (by omega)) fun m em => ?_
    have em : m.val = upto l.count.val C.pack := by rw [em, vpk]; rfl
    refine spec_bind (add_groups_spec W h2.held h2.size.1 hw l m (fun e => em ▸ (lw (plain' (.inr e))).1) (by rw [em, eg]; omega) (em ▸ fac)) ?_
    rintro g ⟨sg, lg, hg⟩
    refine (spec_ok _).2 ⟨h2.values, ⟨h2.rest.1, h2.rest.2.1, h2.rest.2.2.1, by simp only [lg, em]; omega⟩, ?_, sg, ?_⟩
    · simpa only [List.flatMap_append, List.flatMap_singleton, lefts, rights, width, rowWeight, entry, Field.on, if_true, em] using hg
    · have u0 := upto_pos nl.count.1 p0
      have e2 := h2.size.2
      rw [← List.length_pos_iff] at e2 ⊢
      rw [lg, em, Nat.add_pos_iff_pos_or_pos, e2, mul_pos_iff_of_pos_left u0, List.length_pos_iff]
      simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
  · next k =>
    refine spec_bind (add_groups_spec W h2.held h2.size.1 hw l _ (by simp) (by simp [eg]; omega) fun p m => ⟨by simp, (fac p m).2⟩) ?_
    rintro g ⟨sg, lg, hg⟩
    refine (spec_ok _).2 ⟨h2.values, ⟨h2.rest.1, h2.rest.2.1, h2.rest.2.2.1, by simp at lg; simp only [lg]; omega⟩, by simpa [List.flatMap_eq_nil_iff.2] using hg, sg, ?_⟩
    rw [← List.length_pos_iff, lg]; simpa [List.length_pos_iff] using h2.size.2

end Refine.SeedEngineFirm.Slots
