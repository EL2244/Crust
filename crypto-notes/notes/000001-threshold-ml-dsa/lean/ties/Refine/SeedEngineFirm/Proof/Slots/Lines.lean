import Refine.SeedEngineFirm.Proof.Slots.Parts
/-! # What parts, whole lines, dots and last masks add to the claims of all slots -/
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

/-- Each slot holds its part. -/
def Each (C : Field R T) (P : Plan) (t : Test) (u : List (check.Side T)) (G : ℕ → List (Line × List R)) (X Y : ℕ → List R) (Z : ℕ → R) (n : ℕ) : Prop :=
  u.length = P.terms.slots.val ∧ ∀ k (h : k < u.length), Part C P t u[k] (G k) (X k) (Y k) (Z k) n
theorem Each.set {u G X Y Z n} (h : Each C P t u G X Y Z n) {i : ℕ} {c G' X' Y' Z' m} (hc : Part C P t c (G' i) (X' i) (Y' i) (Z' i) m)
    (e : ∀ k, k ≠ i → G' k = G k ∧ X' k = X k ∧ Y' k = Y k ∧ Z' k = Z k) (hm : n ≤ m) : Each C P t (u.set i c) G' X' Y' Z' m := by
  refine ⟨by simp [h.1], fun k hk => ?_⟩
  by_cases k0 : i = k
  · subst k0; simpa using hc
  · obtain ⟨a, b, d, f⟩ := e k (Ne.symm k0)
    rw [List.getElem_set_ne k0, a, b, d, f]; exact (h.2 k (by simpa using hk)).mono hm
theorem Each.congr {u G X Y Z n G' X' Y' Z' m} (h : Each C P t u G X Y Z n)
    (e : ∀ k < P.terms.slots.val, G' k = G k ∧ X' k = X k ∧ Y' k = Y k ∧ Z' k = Z k) (hm : n ≤ m) : Each C P t u G' X' Y' Z' m :=
  ⟨h.1, fun k hk => by obtain ⟨a, b, d, f⟩ := e k (h.1 ▸ hk); rw [a, b, d, f]; exact (h.2 k hk).mono hm⟩

variable {B : check.Big T}
theorem add_parts_spec (L : Laws C P B) (ht : TestOk C P t) (hs : Stands P s x) (hr : RowsThere P t x) {i} (hi : i ∈ nats t.small.val)
    {u : Slice (check.Side T)} {G X Y Z n} (h : Each C P t u.val G X Y Z n) {w : Slice T} {y} (hw : Are C.good C.el w.val y)
    (lw : (line P i).dot = none → upto (line P i).count.val C.pack ≤ w.val.length ∧ Lowered C (line P i) y) :
    check.slots.add_parts B u P s (line P i) w ⦃ r => Each C P t r.val G X Y (fun k => Z k - partsIn (C.on (line P i)) P x k (line P i, y)) n ⦄ := by
  obtain ⟨nl, -⟩ := narrow_at ht hr hi
  have m : i ∈ order t := List.mem_append_left _ hi
  have ok := ht.lines i m
  have th := (hr.2 i m).1
  generalize line P i = l at *
  unfold check.slots.add_parts check.slots.add_parts_loop
  refine index_loop _ (fun k (r : Slice (check.Side T)) => Each C P t r.val G X Y (fun a => Z a - ((l.parts.val.take k).map fun b =>
    if (node P b.val).slot.val = a then ∑ i ∈ range l.count.val, rowWeight (C.on l) (l, y) i * entry (C.on l) l (x.points b.val) i else 0).sum) n)
    _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · intro k it it' r hk e hy
    have hk : k.val < l.parts.val.length := by simpa using hk
    have mp := List.getElem_mem hk
    obtain ⟨p1, p2, -⟩ := ok.2.2.1 _ mp
    have p3 := th (l.parts.val[k.val]).val (by simp only [List.mem_append, nats]; exact .inr (List.mem_map_of_mem mp))
    have d : l.dot = none := by
      by_contra d
      obtain ⟨d, e⟩ := Option.ne_none_iff_exists'.1 d
      have := (ok.2.1 d e).2.2.2.2.2.1
      simp [this] at hk
    simp only [check.slots.add_parts_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ k hk) fun a ea => spec_bind (linear_spec a) fun F ⟨f1, f2, f3⟩ => ?_
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ k hk) fun a' ea' => ?_
    subst ea ea'
    refine spec_bind (node_at _ p1.1) fun N eN => spec_bind (plainLine_spec ..) fun L' eL => ?_
    subst eN eL
    have one : ∀ b ∈ formWires F, b = (l.parts.val[k.val]).val := fun b m => by simpa [formWires, f1, f2] using m
    have lr := hy.1
    step as ⟨c, ec⟩
    refine spec_bind (L.rows s x ht.base hs _ w false ⟨nl.ring, ⟨nl.count.1, nl.count.2.1, by simp [f1, cap]⟩,
      ⟨⟨by simp [f3], by simp [f1, cap], fun b m => one b m ▸ p1⟩, by simp [f3], fun b m => by
        rw [show b = _ from one b (by simpa [reads, starWires, f3] using m)]; exact p3⟩, nofun, nofun, fun _ _ a m => by simp [f3] at m⟩ hw.1
      (lw d).1 (hw.2 ▸ (lw d).2)) fun v hv => spec_bind (L.whole.minus' (ec ▸ (hy.2 _ (by omega)).values.2.2) hv) fun v' hv' => ?_
    step as ⟨c', back, ec', eb⟩
    refine ⟨_, rfl, ?_⟩
    rw [eb, Slice.set_val_eq, ec']
    refine hy.set ((hy.2 _ (by omega)).with_z ⟨hv'.1, hv'.2.trans ?_⟩) (fun a ne => ⟨rfl, rfl, rfl, ?_⟩) le_rfl <;>
      rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append]
    · rw [← sub_sub, hw.2]; simp [plain, f2, rowWeight, entry, Field.on]
    · simp [Ne.symm ne]
  · intro it it' r e hy
    simp only [check.slots.add_parts_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [partsIn] using hy⟩

/-- A line with no slot: lanes from 1 on go to their slots. -/
theorem add_across_spec (L : Laws C P B) (ht : TestOk C P t) (hs : Stands P s x) (hr : RowsThere P t x) {i} (hi : i ∈ nats t.whole.val)
    {u : Slice (check.Side T)} {G X Y Z n} (h : Each C P t u.val G X Y Z n) {w : Slice T} {y} (hw : Are C.good C.el w.val y)
    (lw : (line P i).count.val ≤ w.val.length) : check.slots.add_across B u s (line P i) w ⦃ r => Each C P t r.val G X Y
      (fun k => Z k - if (line P i).slot = none ∧ k ≠ 0 then linearIn C.toChecks x k (line P i, y) else 0) n ⦄ := by
  have m : i ∈ order t := List.mem_append_right _ hi
  obtain ⟨-, -, -, ok⟩ := ht.lines i m
  have th := (hr.2 i m).1
  have r := (ht.whole i hi).2.1
  have s1 := ht.plan.1.2.2.2.2.1
  generalize line P i = l at *
  unfold check.slots.add_across
  cases sl : l.slot with
  | some a => cases l.form.linear <;> exact (spec_ok _).2 (by simpa using h)
  | none =>
    rw [sl] at ok
    obtain ⟨c1, -, -, k1, k2, a, ea, wa⟩ := ok
    have ea : l.form.linear = some a := ea
    have ta := th a.val (by simp [reads, formWires, ea])
    simp only [ea]
    unfold check.slots.add_across_loop
    refine index_loop _ (fun k (r : Slice (check.Side T)) => 1 ≤ k ∧ Each C P t r.val G X Y
      (fun j => Z j - if j ≠ 0 ∧ j < k then y.getD 0 0 * (C.values (x.points a.val)).getD j 0 else 0) n) _ _ _ _ (by simpa [h.1] using s1)
      ⟨by simp, h.congr (fun j _ => ⟨rfl, rfl, rfl, by rw [if_neg (by simp), sub_zero]⟩) le_rfl⟩ ?_ ?_
    · rintro k it it' v hk e ⟨k1, hv⟩
      have hk : k.val < P.terms.slots.val := by simpa [h.1] using hk
      have lv := hv.1
      simp only [check.slots.add_across_loop.body, e, bind_tc_ok]
      step as ⟨c, ec⟩
      refine spec_bind (slice_is hw _ (by simp; omega)) fun t1 h1 => spec_bind (whole_of L.toLevels hs (r ▸ wa) ta) fun d hd => spec_bind hd fun q hq => ?_
      refine spec_bind (slice_is hq.1 k (by omega)) fun t2 h2 => spec_bind (L.whole.times' h1 h2) fun t3 h3 => ?_
      refine spec_bind (L.whole.minus' (ec ▸ (hv.2 _ (by omega)).values.2.2) h3) fun t4 h4 => ?_
      step as ⟨c', back, ec', eb⟩
      refine ⟨_, rfl, by omega, ?_⟩
      rw [eb, Slice.set_val_eq, ec']
      refine hv.set ((hv.2 _ (by omega)).with_z (by simpa [show k.val ≠ 0 by omega] using h4)) (fun j e => ⟨rfl, rfl, rfl, ?_⟩) le_rfl
      exact congrArg _ (if_congr (by omega) rfl rfl)
    · rintro it it' v e ⟨-, hv⟩
      simp only [check.slots.add_across_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, hv.congr (fun j hj => ⟨rfl, rfl, rfl, ?_⟩) le_rfl⟩
      simp [linearIn, sl, plain, ea, k1, k2, rowWeight, entry, r, L.unshifted.1.symm, h.1, hj]

theorem lefts_eq : check.slots.add_products_loop0_loop0 B = check.add_whole_loop0_loop0 B.WholeInst := by
  funext _ _ _ _ _
  unfold check.slots.add_products_loop0_loop0 check.add_whole_loop0_loop0 check.slots.add_products_loop0_loop0.body check.add_whole_loop0_loop0.body
  rfl
theorem products_eq : check.slots.add_products_loop0 B = check.add_whole_loop0 B.WholeInst := by
  funext _ _ _ _ _ _ _
  unfold check.slots.add_products_loop0 check.add_whole_loop0 check.slots.add_products_loop0.body check.add_whole_loop0.body
  rw [lefts_eq]; rfl
theorem whole_facts {l : Line} (ok : LineOk P l) (r : l.ring = C.whole) (ne : C.small ≠ C.whole) (s1 : 1 ≤ P.terms.slots.val) (y : List R) :
    (∀ a ∈ l.form.linear, ∃ k, IsWire P a.val C.whole k ∧ l.count.val ≤ k) ∧ (∀ a ∈ l.wire, IsWire P a.val C.whole l.count.val) ∧
    (∀ a ∈ l.public, Replied P a.val C.whole l.count.val) ∧ (∀ p ∈ l.form.products.val, IsWire P p.1.val C.whole l.count.val ∧
      IsWire P p.2.val C.whole l.count.val) ∧ linearIn C.toChecks x (l.slot.elim 0 (·.val)) (l, y) =
      ∑ i ∈ range l.count.val, y.getD i 0 * plain C.toChecks x l i := by
  obtain ⟨-, -, -, ok⟩ := ok
  rw [← r]
  cases sl : l.slot with
  | some a =>
    rw [sl] at ok
    exact ⟨fun b e => ⟨_, ok.2.1.2.2 _ (by simp [formWires, Option.mem_def.1 e]), le_rfl⟩, ok.2.2.2.1, ok.2.2.2.2, fun p e =>
      ⟨ok.2.1.2.2 _ (pair_mem e).1, ok.2.1.2.2 _ (pair_mem e).2⟩, by simp [linearIn, sl, rowWeight, r, ne.symm]⟩
  | none =>
    rw [sl] at ok
    obtain ⟨c1, k0, -, k1, k2, a, ea, wa⟩ := ok
    exact ⟨fun b e => ⟨_, Option.mem_unique e ea ▸ wa, by omega⟩, by simp [k1], by simp [k2], by simp [k0],
      by simp [linearIn, sl, rowWeight, r, ne.symm, c1]⟩
theorem products_spec (W : Words64) (L : Laws C P B) (hs : Stands P s x) {l : Line} (l' : Line) (e : l'.count = l.count ∧ l'.form.products = l.form.products)
    (r : l.ring = C.whole) (hp : ∀ p ∈ l.form.products.val, IsWire P p.1.val C.whole l.count.val ∧ IsWire P p.2.val C.whole l.count.val)
    (th : ∀ w ∈ formWires l.form, (x.points w).There) {w : Slice T} {y} (hw : Are C.good C.el w.val y) (lw : l.count.val ≤ w.val.length)
    {u v : alloc.vec.Vec T} {X Y} (hu : Are C.good C.el u.val X) (hv : Are C.good C.el v.val Y)
    (lu : u.val.length + l.count.val * l.form.products.val.length < 2 ^ 60) (lv : v.val.length + l.count.val * l.form.products.val.length < 2 ^ 60) :
    check.slots.add_products B s l' w u v ⦃ u' v' => Are C.good C.el u'.val (X ++ lefts C.toChecks x.points (l, y)) ∧
      Are C.good C.el v'.val (Y ++ rights C.toChecks x.points (l, y)) ⦄ := by
  rw [check.slots.add_products, products_eq, e.1, e.2]
  exact whole_products L.whole hs W (n := 0) { l with form := { l.form with linear := none }, wire := none, «public» := none, slot := some 0#usize }
    ⟨⟨r, L.unshifted.1⟩, fun p m => ⟨⟨(hp p m).1, th _ (pair_mem (F := l.form) m).1⟩, (hp p m).2, th _ (pair_mem (F := l.form) m).2⟩, nofun, nofun, nofun, .inr ⟨_, rfl, rfl⟩⟩
    w u v hw lw hu hv lu lv
theorem own_whole_spec (W : Words64) (L : Laws C P B) (ht : TestOk C P t) (hs : Stands P s x) (hr : RowsThere P t x) {i} (hi : i ∈ nats t.whole.val)
    {c G X Y z n} (h : Part C P t c G X Y z n) (hn : n + (line P i).count.val * (line P i).form.products.val.length < 2 ^ 40) {w : Slice T} {y}
    (hw : Are C.good C.el w.val y) (lw : (line P i).count.val ≤ w.val.length) : check.slots.own_whole B c s (line P i) w ⦃ c' => Part C P t c' G
      (X ++ lefts C.toChecks x.points (line P i, y)) (Y ++ rights C.toChecks x.points (line P i, y))
      (z - linearIn C.toChecks x ((line P i).slot.elim 0 (·.val)) (line P i, y)) (n + (line P i).count.val * (line P i).form.products.val.length) ⦄ := by
  have m : i ∈ order t := List.mem_append_right _ hi
  have ok := ht.lines i m
  obtain ⟨t1, t2, t3, -⟩ := hr.2 i m
  have r := (ht.whole i hi).2.1
  have s1 := ht.plan.1.2.2.2.2.1
  have ne := L.unshifted.1
  generalize line P i = l at *
  obtain ⟨f1, f2, f3, f4, f5⟩ := whole_facts (x := x) ok r ne s1 y
  let S (o : Option Usize) (v : ℕ → Vec) : R := ∑ i ∈ range l.count.val, y.getD i 0 * o.elim 0 fun a => (C.values (v a.val)).getD i 0
  unfold check.slots.own_whole
  refine spec_bind (Pₘ := fun p => p.2 = l.form.linear ∧ Part C P t p.1 G X Y (z - S l.form.linear x.points) n) ?_ ?_
  · cases e : l.form.linear with
    | none => exact (spec_ok _).2 ⟨rfl, by simpa [S] using h⟩
    | some a =>
      obtain ⟨k, wa, hk⟩ := f1 a e
      refine spec_bind (head_spec hw _ lw) fun p hp => spec_bind (whole_of L.toLevels hs wa (t1 _ (by simp [reads, formWires, e]))) fun d hd => ?_
      refine spec_bind hd fun q hq => spec_bind (head_spec hq.1 _ (by omega)) fun q' hq' => ?_
      refine spec_bind (L.whole.dot' hp.1 hq'.1 (hp.2.trans hq'.2.symm)) fun v hv => spec_bind (L.whole.minus' h.values.2.2 hv) fun v' hv' => ?_
      exact (spec_ok _).2 ⟨rfl, h.with_z (by simpa only [S, dot_takes, Option.elim_some] using hv')⟩
  rintro ⟨c1, o⟩ ⟨e1, h1⟩
  refine spec_bind (Pₘ := fun p => Part C P t p.1 G X Y (z - S l.form.linear x.points + S l.wire x.points) n) ?_ ?_
  · cases e : l.wire with
    | none => exact (spec_ok _).2 (by simpa [S] using h1)
    | some a =>
      refine spec_bind (head_spec hw _ lw) fun p hp => spec_bind (whole_of L.toLevels hs (f2 a e) (t2 a e)) fun d hd => spec_bind hd fun q hq => ?_
      refine spec_bind (L.whole.dot' hp.1 hq.1 (hp.2.trans hq.2.symm)) fun v hv => spec_bind (L.whole.plus' h1.values.2.2 hv) fun v' hv' => ?_
      exact (spec_ok _).2 (h1.with_z (by simpa only [S, dot_take, Option.elim_some] using hv'))
  rintro ⟨c2, o1⟩ h2
  refine spec_bind (Pₘ := fun p => Part C P t p.1 G X Y (z - S l.form.linear x.points + S l.wire x.points + S l.public x.publics) n) ?_ ?_
  · cases e : l.public with
    | none => exact (spec_ok _).2 (by simpa [S] using h2)
    | some a =>
      refine spec_bind (head_spec hw _ lw) fun p hp => spec_bind (public_spec s a (hs.publics.1 ▸ (f3 a e).1)) fun d ed => ?_
      have hd := (f3 a e).vec hs.publics (t3 a e).2
      rw [getElem!_pos s.publics.val _ (hs.publics.1 ▸ (f3 a e).1), ← ed] at hd
      refine spec_bind (L.whole.of _ _ _ d _ hd (t3 a e).1) fun q hq => ?_
      refine spec_bind (L.whole.dot' hp.1 hq.1 (hp.2.trans hq.2.symm)) fun v hv => spec_bind (L.whole.plus' h2.values.2.2 hv) fun v' hv' => ?_
      exact (spec_ok _).2 (h2.with_z (by simpa only [S, dot_take, Option.elim_some] using hv'))
  rintro ⟨c3, o2⟩ h3
  dsimp only at h3
  have b3 := h3.rest.2.2.2
  have := h3.values.1.length; have := h3.values.2.1.length; have := h3.rest.2.2.1
  refine spec_bind (products_spec W L hs _ ⟨rfl, rfl⟩ r f4 (fun w m => t1 w (by simp [reads, m])) hw lw h3.values.1 h3.values.2.1
    (by omega) (by omega)) ?_
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  refine (spec_ok _).2 ?_
  have := h3.grow (m := n + l.count.val * l.form.products.val.length) hu hv (by rw [lefts_length, rights_length])
    (by rw [lefts_length]; simp [width, r, ne.symm])
  convert this using 1
  rw [f5]
  simp only [S, plain, entry, r, if_neg ne.symm, mul_sub, sum_sub_distrib]
  ring

theorem add_dot_spec (L : Laws C P B) (ht : TestOk C P t) (hs : Stands P s x) (hr : RowsThere P t x) {i} (hi : i ∈ nats t.small.val)
    {c G X Y z n} (h : Part C P t c G X Y z n) (hn : n < 2 ^ 40) {w : Slice T} {y} (hw : Are C.good C.el w.val y)
    (lw : ∀ d ∈ (line P i).dot, (asRead d C.pack).rows.val * d.outer.val ≤ w.val.length) : check.slots.add_dot B c P s (line P i) w ⦃ c' =>
      Part C P t c' G (X ++ dotLefts C.toChecks x.points (line P i, y)) (Y ++ dotRights C.toChecks x.points (line P i, y))
        (z - dotPlain (C.on (line P i)) x (line P i, y)) (n + Check.joined P i) ⦄ := by
  obtain ⟨nl, -⟩ := narrow_at ht hr hi
  have m : i ∈ order t := List.mem_append_left _ hi
  have := h.rest.2.2.2
  have := h.values.1.length; have := h.values.2.1.length; have := h.rest.2.2.1
  unfold check.slots.add_dot
  cases e : (line P i).dot with
  | none => exact (spec_ok _).2 (by simpa [dotLefts, dotRights, dotPlain, e] using h.mono (by omega))
  | some d =>
    obtain ⟨tl, tr⟩ := (hr.2 i m).2.2.2.2 d e
    simp only [core.option.Option.is_some, Option.isSome_some, if_true]
    refine spec_bind (L.joined s x ht.base hs _ d w c.x c.y nl (ht.lines i m) e tl tr hw.1 (lw d e) (by omega) (by omega)) ?_
    rintro ⟨r, u, v⟩ ⟨h1, hu, hv⟩
    rw [hw.2] at h1 hu hv
    refine spec_bind (L.whole.minus' h.values.2.2 h1) fun a ha => (spec_ok _).2 ?_
    have := (h.with_z ha).grow (m := n + Check.joined P i) (hu.are h.values.1) (hv.are h.values.2.1)
      (by rw [(dot_lengths ..).1, (dot_lengths ..).2]) (by rw [(dot_lengths ..).1]; rfl)
    simpa [dotPlain, e, Field.on] using this

theorem add_lasts_spec (W : Words64) (L : Laws C P B) (ht : TestOk C P t) (hs : Stands P s x) (hr : RowsThere P t x) {u : Slice (check.Side T)} {G X Y Z n}
    (h : Each C P t u.val G X Y Z n) (hn : n < 2 ^ 40) (without : U64) : check.slots.add_lasts B u t s without ⦃ r =>
      r.val.map (·.groups) = u.val.map (·.groups) ∧ Each C P t r.val G
      (fun k => X k ++ (lastsIn t k).map fun a => head C x a.mask) (fun k => Y k ++ (lastsIn t k).map fun _ => 0) Z (n + 32) ⦄ := by
  have := umax W
  have ll := ht.lasts_le
  obtain ⟨z, hz, zero⟩ := L.whole.zero
  unfold check.slots.add_lasts check.slots.add_lasts_loop
  refine index_loop _ (fun j (r : Slice (check.Side T)) => r.val.map (·.groups) = u.val.map (·.groups) ∧ Each C P t r.val G
    (fun k => X k ++ ((t.lasts.val.take j).filter (·.slot.val = k)).map fun a => head C x a.mask)
    (fun k => Y k ++ ((t.lasts.val.take j).filter (·.slot.val = k)).map fun _ => 0) Z (n + j)) _ _ _ _ (by simp) ⟨rfl, by simpa using h⟩ ?_ ?_
  · rintro j it it' v hj e ⟨eg, hv⟩
    have hj : j.val < t.lasts.val.length := by simpa using hj
    have m := List.getElem_mem hj
    obtain ⟨sl, wm, -⟩ := ht.lasts.2.2.2 _ m
    have lv := hv.1
    have hp := hv.2 _ (show t.lasts.val[j.val].slot.val < v.val.length by omega)
    have := hp.rest.2.2.2
    have := hp.values.1.length; have := hp.values.2.1.length; have := hp.rest.2.2.1
    simp only [check.slots.add_lasts_loop.body, e, bind_tc_ok, hz]
    step as ⟨a, ea⟩
    step as ⟨a', ea'⟩
    subst ea ea'
    refine spec_bind (whole_of L.toLevels hs wm (hr.1 _ m)) fun d hd => spec_bind hd fun q hq => ?_
    refine spec_bind (slice_is hq.1 _ (by simp [hq.2])) fun y hy => ?_
    step with last_mask
    step as ⟨b, eb⟩
    simp only [eb, Bool.false_eq_true, if_false, bind_tc_ok]
    step as ⟨c, back, ec, eb⟩
    subst ec eb
    step as ⟨p, ep⟩
    step as ⟨c, back, ec, eb⟩
    simp only [Slice.set_val_eq, List.getElem_set_self] at ec
    subst ec eb
    step as ⟨q', eq'⟩
    refine ⟨_, rfl, by
      rw [← eg]; simp only [Slice.set_val_eq, List.set_set, List.map_set]
      exact List.ext_getElem (by simp) fun k _ _ => by
        rw [List.getElem_set]; split
        · next e => subst e; rw [List.getElem_map]
        · rfl, ?_⟩
    simp only [Slice.set_val_eq, List.set_set]
    refine hv.set ?_ (fun k e => by rw [List.take_succ_eq_append_getElem hj, List.filter_append]; simp [Ne.symm e]) (by omega)
    simp only [List.take_succ_eq_append_getElem hj, List.filter_append, List.map_append, ← List.append_assoc, List.filter_singleton, decide_true, cond_true]
    exact hp.grow (ep ▸ hp.values.1.push hy) (eq' ▸ hp.values.2.1.push zero) rfl (by simp)
  · rintro it it' v e ⟨eg, hv⟩
    simp only [check.slots.add_lasts_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, eg, hv.congr (fun k _ => by simp [lastsIn]) (by simp; omega)⟩

end Refine.SeedEngineFirm.Slots
