import Refine.SeedEngineFirm.Proof.Dispute.RowMath
/-! # The weighted rows of a small line -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

variable {P : Plan} {s : store.Store} {x : Mem} {L : Line} {base : field.Base}
theorem Pointed.group (A : Laws C P I) (hb : IsBase C P base) {count : Usize} {d y} (h : Pointed C P count.val d y) (hc : count.val < cap)
    (a z : Usize) (h1 : a.val < z.val) (h2 : z.val ≤ count.val) (h3 : z.val ≤ (a.val / C.pack + 1) * C.pack) :
    I.group base d count a z ⦃ r => C.Is r (∑ i ∈ Ico a.val z.val, C.basis ^ (i % C.pack) * y i) ⦄ := by
  obtain ⟨w, e, ⟨ring, r, g, t⟩ | ⟨r, g⟩⟩ := h
  all_goals rw [← sum_congr rfl fun i m => congrArg _ (e i ((mem_Ico.1 m).2.trans_le h2))]
  exacts [A.group base ring _ count a z d w hb r (.inr rfl) g t hc h1 h2 h3, A.groupWide base count a z d w hb r g hc h1 h2 h3]
theorem grouped_spec (W : Words64) (A : Laws C P I) (hb : IsBase C P base) {count : Usize} {d y} (h : Pointed C P count.val d y) (hc : count.val < cap)
    {w : Slice T} {f} (hw : C.Are w.val f) (hl : upto count.val C.pack ≤ f.length) (a z : Usize) (h1 : a.val ≤ z.val) (h2 : z.val ≤ count.val) :
    rows.grouped I base d count w a z ⦃ r => C.Is r (∑ i ∈ Ico a.val z.val, f.getD (i / C.pack) 0 * C.basis ^ (i % C.pack) * y i) ⦄ := by
  obtain ⟨o, ho, zero⟩ := A.whole.zero
  obtain ⟨⟨pk, hpk, epk⟩, p0, p8⟩ := A.pack
  have big := umax W
  have len : w.val.length = f.length := Are.length hw
  unfold rows.grouped rows.grouped_loop
  simp only [ho, bind_tc_ok]
  refine loop.spec_decr_nat (fun p => z.val - p.2.val) (fun p => a.val ≤ p.2.val ∧ p.2.val ≤ z.val ∧
    C.Is p.1 (∑ i ∈ Ico a.val p.2.val, f.getD (i / C.pack) 0 * C.basis ^ (i % C.pack) * y i)) _ _ _ ?_ ⟨le_rfl, h1, by rw [Ico_self, sum_empty]; exact zero⟩
  rintro ⟨o, k⟩ ⟨g1, g2, g3⟩
  dsimp only at g1 g2 g3
  simp only [rows.grouped_loop.body, hpk, bind_tc_ok]
  split
  swap
  · next c => exact (spec_ok _).2 (by rwa [show z.val = k.val by scalar_tac])
  next c =>
  have c : k.val < z.val := by scalar_tac
  have := div_lt_upto (c.trans_le h2) p0
  have := Nat.div_le_self k.val C.pack
  have lt : k.val < (k.val / C.pack + 1) * C.pack := by rw [← Nat.div_lt_iff_lt_mul p0]; omega
  have hc' := hc
  rw [cap_eq] at hc'
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  refine spec_bind (mul_ok W _ _ (by rw [e2, e1, epk]; nlinarith)) fun n en => ?_
  rw [e2, e1, epk] at en
  refine spec_bind (Pₘ := fun e : Usize => e.val = min n.val z.val) (by split <;> simp <;> scalar_tac) fun e he => ?_
  step as ⟨i5, e5⟩
  refine spec_bind (slice_is hw i5 (by rw [e5, epk]; omega)) fun t ht => ?_
  refine spec_bind (h.group A hb hc k e (by omega) (by omega) (by omega)) fun t1 q1 => ?_
  refine spec_bind (A.whole.times' ht q1) fun t2 q2 => spec_bind (A.whole.plus' g3 q2) fun o1 q3 => (spec_ok _).2 ?_
  refine ⟨show a.val ≤ e.val by omega, show e.val ≤ z.val by omega, ?_, show z.val - e.val < z.val - k.val by omega⟩
  rw [← sum_Ico_consecutive _ g1 (show k.val ≤ e.val by omega)]
  refine ⟨q3.1, q3.2.trans (congrArg _ ?_)⟩
  rw [mul_sum, e5, epk]
  refine sum_congr rfl fun i m => ?_
  obtain ⟨m1, m2⟩ := mem_Ico.1 m
  rw [show i / C.pack = k.val / C.pack from le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul p0).2
    (show i < (k.val / C.pack + 1) * C.pack by omega))) (Nat.div_le_div_right m1), mul_assoc]

/-- What the calls on a small line need. -/
structure OnRow (C : Dead R T) (I : field.Whole T) (u : sums.View) (x : Mem) (L : Line) (w : List T) (f : List R) : Prop where
  words : Words64
  laws : Laws C u.plan I
  stands : Stands u.plan u.store x
  there : RowThere u.plan x L
  line : AtLine C u.plan (C.on L, L, f)
  ring : C.narrow L.ring
  weights : C.Are w f
variable {w : Slice T} {f : List R}
theorem OnRow.kind (h : OnRow C I u x L w.val f) : (L.dot = none → Slots.Lowered C.toField L f) ∧ (∀ n, L.ring = .Z n → L.wire = none ∧ L.parts.val = []) ∧
    L.dot.elim (upto L.count.val C.pack) (fun d => (asRead d C.pack).rows.val * d.outer.val) ≤ f.length := by
  rcases h.line.kind with k | k
  · exact absurd k.1 (h.laws.apart _ h.ring)
  · exact k.2.2.2
theorem OnRow.plan (h : OnRow C I u x L w.val f) : Slots.Base u.plan :=
  ⟨h.there.plan.terms, fun a m => ⟨(h.there.plan.nodes a m).2.1, (h.there.plan.nodes a m).2.2.1⟩⟩
theorem OnRow.groups (h : OnRow C I u x L w.val f) (d : L.dot = none) : upto L.count.val C.pack ≤ f.length := by simpa [d] using h.kind.2.2

theorem part_spec (h : OnRow C I u x L w.val f) {a} (ha : a ∈ L.parts.val) (p z : Usize) (h1 : p.val ≤ z.val) (h2 : z.val ≤ L.count.val) :
    rows.part I u L a w (p, z) ⦃ r => C.Is r (∑ i ∈ Ico p.val z.val, factor C (C.on L, L, f) i * (C.lanes (x.points a.val)).getD i 0) ⦄ := by
  have d : L.dot = none := Option.eq_none_iff_forall_ne_some.2 fun d e => by simp [(h.there.ok.2.1 d e).2.2.2.2.2.1] at ha
  have g := (h.there.ok.2.2.1 a ha).1
  have t := h.there.parts a ha
  have cut : (do
      let r ← I.RING
      let b ← field.Base.of u.plan.terms r
      let d ← store.Store.point u.store a
      rows.grouped I b d L.count w p z) ⦃ r => C.Is r (∑ i ∈ Ico p.val z.val, factor C (C.on L, L, f) i * (C.lanes (x.points a.val)).getD i 0) ⦄ := by
    simp only [h.laws.rings.1, bind_tc_ok, factor_small d]
    refine spec_bind (h.laws.base h.there.plan.terms _ rfl) fun base hb => spec_bind (h.there.point h.stands g) fun y hy => ?_
    exact grouped_spec h.words h.laws hb ⟨_, fun _ _ => rfl, .inl ⟨_, h.ring, hy, t⟩⟩ h.there.count h.weights (h.groups d) p z h1 h2
  simp only [rows.part, uncurry_apply_pair]
  split
  swap; · exact cut
  split
  swap; · exact cut
  next e1 e2 =>
  subst e1 e2
  refine spec_bind (linear_spec a) fun F ⟨f1, f2, f3⟩ => spec_bind (plainLine_spec ..) fun L' e => ?_
  have wires : formWires F = [a.val] := by simp [formWires, f1, f2]
  refine spec_mono (h.laws.rows _ x h.plan h.stands L' w false ?_ h.weights.1 (by rw [e, Are.length h.weights]; exact h.groups d)
    (by rw [e, h.weights.2]; exact h.kind.1 d)) fun r g => ?_
  · subst e
    exact ⟨h.ring, ⟨h.there.ok.1, h.there.count, by simp [f1, cap]⟩, ⟨⟨by simp [f3], by simp [f1, cap], by simpa [wires] using g⟩, by simp [f3],
      by simpa [Batch.reads, starWires, f3, wires] using t⟩, nofun, nofun, fun _ _ a m => by simp [f3] at m⟩
  · subst e
    simp only [h.weights.2, rowWeight, plain, entry, Field.on, f2, range_eq_Ico, if_true, Bool.false_eq_true, if_false, Option.elim, sub_zero] at g
    simp only [factor_small d]
    exact g
theorem row_parts_spec (h : OnRow C I u x L w.val f) (p z : Usize) (h1 : p.val ≤ z.val) (h2 : z.val ≤ L.count.val) (o : Slice T) {g}
    (ho : Tally C.good C.el o.val u.plan.terms.slots.val g) : rows.add_parts I u (L, L.parts.deref) w (p, z) o ⦃ r =>
      Tally C.good C.el r.val u.plan.terms.slots.val fun t => g t + ∑ i ∈ Ico p.val z.val, factor C (C.on L, L, f) i *
        (L.parts.val.map fun a => if (node u.plan a.val).slot.val = t then (C.lanes (x.points a.val)).getD i 0 else 0).sum ⦄ := by
  refine Batch.Proof.list_loop L.parts.val _ (fun l r => Tally C.good C.el r.val u.plan.terms.slots.val fun t => g t + ∑ i ∈ Ico p.val z.val,
    factor C (C.on L, L, f) i * (l.map fun a => if (node u.plan a.val).slot.val = t then (C.lanes (x.points a.val)).getD i 0 else 0).sum) _ _ o
    (by simp) (by simpa using ho) ?_ ?_
  · intro k it it' r hk e hr _
    have m := List.getElem_mem hk
    have ok := h.there.ok.2.2.1 _ m
    simp only [rows.add_parts_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (Slice.index_usize_spec _ k (by simpa using hk)) fun a ea => ?_
    obtain rfl : a = L.parts.val[k.val] := by simpa using ea
    refine spec_bind (node_at _ ok.1.1) fun n en => ?_
    subst en
    refine spec_bind (hr.read _ ok.2.1) fun t ht => spec_bind (Slice.index_usize_spec _ k (by simpa using hk)) fun a ea => ?_
    obtain rfl : a = L.parts.val[k.val] := by simpa using ea
    refine spec_bind (part_spec h m p z h1 h2) fun t1 g1 => spec_bind (h.laws.whole.plus' ht g1) fun t2 g2 => ?_
    refine spec_bind (hr.write _ ok.2.1 g2) fun r' g3 => (spec_ok _).2 ⟨_, rfl, g3.congr fun t _ => ?_⟩
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, mul_add, sum_add_distrib, add_assoc]
    split <;> simp
  · intro it it' r e hr
    simp only [rows.add_parts_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩

theorem factors_on (h : OnRow C I u x L w.val f) (p z : Usize) (h1 : p.val ≤ z.val) (h2 : z.val ≤ L.count.val) :
    rows.factors I L w p z ⦃ r => C.Are r.val ((List.range' p.val (z.val - p.val)).map (factor C (C.on L, L, f))) ⦄ := by
  have := h.there.count
  have big := umax h.words
  rw [cap_eq] at this
  unfold rows.factors rows.factors_loop
  step as ⟨n, hn⟩
  refine spec_mono (Proof.push_loop (·.val) _ (fun j t => C.Is t (factor C (C.on L, L, f) j)) (fun _ _ => True) p z _ h1 trivial ?_ ?_) ?_
  · intro i it it' o _ hi e l _
    simp only [rows.factors_loop.body, e, bind_tc_ok]
    refine spec_bind (factor_on h.words h.laws h.line h.weights i (hi.trans_le h2)) fun t ht => ?_
    simp at l
    step as ⟨o', ho'⟩
    exact ⟨o', t, rfl, ho', ht⟩
  · intro it it' o e
    simp only [rows.factors_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rintro r ⟨-, l, e, g⟩
    rw [e, with_capacity_val, List.nil_append]
    refine ⟨fun a m => ?_, Proof.map_of_rel (g.imp fun _ _ k => k.2)⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    exact ((List.forall₂_iff_get.1 g).2 i hi (g.length_eq ▸ hi)).1
theorem some_rows_spec (h : OnRow C I u x L w.val f) (hb : IsBase C u.plan base) {d y} (hd : Pointed C u.plan L.count.val d y) (p z : Usize)
    (h1 : p.val ≤ z.val) (h2 : z.val ≤ L.count.val) :
    rows.some_rows I base L d w (p, z) ⦃ r => C.Is r (∑ i ∈ Ico p.val z.val, factor C (C.on L, L, f) i * y i) ⦄ := by
  unfold rows.some_rows
  cases e : L.dot with
  | none =>
    simp only [core.option.Option.is_none, Option.isNone_none, if_true, factor_small e]
    exact grouped_spec h.words h.laws hb hd h.there.count h.weights (h.groups e) p z h1 h2
  | some d' =>
    simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false]
    refine spec_bind (factors_on h p z h1 h2) fun a ha => ?_
    have len : a.val.length = z.val - p.val := by simpa using Are.length ha
    obtain ⟨y', g, ⟨ring, r, g1, t⟩ | ⟨r, -⟩⟩ := hd
    · refine spec_mono (h.laws.lanes base ring _ L.count p d y' a.deref hb r (.inr rfl) g1 t h.there.ok.1 h.there.count (by simp; omega)
        (by simpa using ha.1)) fun r k => ?_
      rw [deref_val, ha.2, len] at k
      rw [sum_Ico_eq_sum_range]
      refine ⟨k.1, k.2.trans (sum_congr rfl fun i m => ?_)⟩
      have m := mem_range.1 m
      rw [g _ (by omega), List.getD_eq_getElem _ _ (by simpa using m)]
      simp
    · have := (h.laws.narrow _ h.ring).2
      rw [show C.cls = 3 from r] at this
      rcases (h.there.ok.2.1 d' e).1.1 with c | c <;> rw [c] at this <;> cases this
theorem all_rows_spec (h : OnRow C I u x L w.val f) :
    rows.all_rows I u L w ⦃ r => C.Is r (∑ i ∈ range L.count.val, factor C (C.on L, L, f) i * ownBy C.lanes x L i) ⦄ := by
  have nr := h.there.narrow h.ring
  have len := Are.length h.weights
  unfold rows.all_rows
  cases e : L.dot with
  | none =>
    simp only [core.option.Option.is_none, Option.isNone_none, if_true]
    refine spec_mono (h.laws.rows _ x h.plan h.stands L w true nr h.weights.1 (len ▸ h.groups e) (h.weights.2 ▸ h.kind.1 e)) fun r g => ?_
    simpa only [h.weights.2, if_true, row_own e h.there.star, factor, e, Option.elim_none, Field.Is, Is] using g
  | some d =>
    simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false]
    obtain ⟨fit, -, c, p0, -⟩ := h.there.ok.2.1 d e
    refine spec_bind (h.laws.joined _ x h.plan h.stands L d w _ _ nr h.there.ok e (h.there.dot d e).1 (h.there.dot d e).2 h.weights.1
      (by simpa [e, len] using h.kind.2.2) (by simp) (by simp)) ?_
    rintro ⟨t, a, a'⟩ ⟨g1, g2, g3⟩
    have g2 := g2.are are_nil
    have g3 := g3.are are_nil
    simp only [List.nil_append, dotLefts, dotRights, e, Option.toList_some, List.flatMap_singleton, h.weights.2] at g1 g2 g3
    refine spec_bind (h.laws.whole.dot' (a := a.deref) (b := a'.deref) (by simpa using g2) (by simpa using g3)
      (by simp [g2.length, g3.length, joinedLeft, joinedRight])) fun t1 g4 => ?_
    rw [joins_holds R C.basis d C.pack f fun a => C.lanes (x.points a)] at g4
    refine spec_mono (h.laws.whole.plus' g1 g4) fun r g => ?_
    rw [over_eq (C.on L) e fit.2.1, over_eq (C.on L) e fit.2.1, ← sum_add_distrib, ← c] at g
    simpa only [← mul_add, dot_own e p0, Field.Is, Is] using g
/-- The points that are kept are those of line number k, if it is the line L. -/
theorem own_rows_spec (h : OnRow C I u x L w.val f) (k p z : Usize) (h1 : p.val ≤ z.val) (h2 : z.val ≤ L.count.val) (kept : Usize × store.Data)
    (hk : kept.1 = k → Pointed C u.plan L.count.val kept.2 (ownBy C.lanes x L)) : rows.own_rows I u (L, k) w (p, z) kept ⦃ r kept' =>
      C.Is r (∑ i ∈ Ico p.val z.val, factor C (C.on L, L, f) i * ownBy C.lanes x L i) ∧
      (kept' = kept ∨ kept'.1 = k ∧ Pointed C u.plan L.count.val kept'.2 (ownBy C.lanes x L)) ⦄ := by
  obtain ⟨j, d⟩ := kept
  have cut : (do
      let r ← I.RING
      let base ← field.Base.of u.plan.terms r
      let (i4, d) ← if j != k then do
          let d1 ← rows.points u.store base L
          ok (k, d1)
        else ok (j, d)
      let t ← rows.some_rows I base L d w (p, z)
      ok (t, (i4, d))) ⦃ r kept' => C.Is r (∑ i ∈ Ico p.val z.val, factor C (C.on L, L, f) i * ownBy C.lanes x L i) ∧
      (kept' = (j, d) ∨ kept'.1 = k ∧ Pointed C u.plan L.count.val kept'.2 (ownBy C.lanes x L)) ⦄ := by
    simp only [h.laws.rings.1, bind_tc_ok]
    refine spec_bind (h.laws.base h.there.plan.terms _ rfl) fun base hb => ?_
    refine spec_bind (Pₘ := fun a : Usize × store.Data => a.1 = k ∧ Pointed C u.plan L.count.val a.2 (ownBy C.lanes x L)) ?_ ?_
    · split
      · exact spec_bind (row_points_spec h.words h.laws.known h.stands h.there h.ring (fun n e => (h.kind.2.1 n e).1) hb) fun _ g => (spec_ok _).2 ⟨rfl, g⟩
      · next c =>
        have c : j = k := UScalar.eq_of_val_eq (by simpa using c)
        exact (spec_ok _).2 ⟨c, hk c⟩
    rintro ⟨j', d'⟩ g
    exact spec_bind (some_rows_spec h hb g.2 p z h1 h2) fun t ht => (spec_ok _).2 ⟨ht, .inr g⟩
  simp only [rows.own_rows, uncurry_apply_pair]
  split
  swap; · exact cut
  split
  swap; · exact cut
  next e1 e2 =>
  subst e1 e2
  exact spec_bind (all_rows_spec h) fun t ht => (spec_ok _).2 ⟨by rw [range_eq_Ico] at ht; exact ht, .inl rfl⟩

end Refine.SeedEngineFirm.Dispute
