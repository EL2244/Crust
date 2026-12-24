import Refine.SeedEngineFirm.Proof.Dispute.Cells
/-! # Z as a sum -/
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

variable {s : sums.Sum T} {y : Sum R} {f : List R}
/-- What a line gives to Z in slot n. -/
def lineTerms (C : Dead R T) (v : View R) (n : ℕ) (l : Checks R × Line × List R) : List (At × R) :=
  if l.2.1.slot = none then l.2.1.form.linear.toList.map fun a => (At.lane a.val n, -l.2.2.getD 0 0) else
    (l.2.1.parts.val.filter fun a => (node v.P a.val).slot.val = n).flatMap (onCells C l (-1)) ++
      if inSlot n l.2 then l.2.1.form.linear.toList.flatMap (onCells C l (-1)) ++ l.2.1.wire.toList.flatMap (onCells C l 1) else []
def replyTerm (C : Dead R T) (v : View R) (l : Checks R × Line × List R) : R := l.2.1.public.elim 0 fun u =>
  ((cells C l.2.1).map fun i => factor C l i * C.lane l.2.1.ring (v.x.publics u.val) i).sum
theorem AtLine.ring {P l} (h : AtLine C P l) : l.2.1.ring = C.whole ∨ C.narrow l.2.1.ring := h.kind.imp (·.1) (·.1)
theorem AtLine.cls {P l} (L : Laws C P I) (h : AtLine C P l) : classOf l.2.1.ring = C.cls := h.ring.elim (fun e => e ▸ rfl) fun e => (L.narrow _ e).2
section
variable (h : On C I u v.toSeen) {l} (hl : AtLine C v.P l) {w : Slice T} (hw : C.Are w.val l.2.2) (a : Usize) (hf : Holds f a.val l.2.2)
  (hp : C.pack ≤ f.length ∧ ∀ i < C.pack, f.getD i 0 = C.basis ^ i)
include h hl hw hf hp
theorem add_cells {β} (K : Line) (e : K.ring = l.2.1.ring ∧ K.count = l.2.1.count ∧ K.dot = l.2.1.dot) (x : Wire) {sign z} (hx : C.Is sign z) {s y}
    (hs : Fixed C s y f) (hb : y.terms.length + l.2.1.count.val < 2 ^ 56) {k : sums.Sum T → Result β} {post}
    (hk : ∀ r, Fixed C r ⟨y.terms ++ onCells C l z x, y.constant⟩ f → k r ⦃ post ⦄) : (do
      let v1 ← folds.blocks I K x sign (w, a)
      let r ← folds.add_blocks I s v1.deref
      k r) ⦃ post ⦄ := by
  refine spec_bind (blocks_spec h.words h.laws hl K e x hx hw a hf hp) fun o ⟨o1, o2⟩ => ?_
  refine spec_bind (add_blocks_spec h.words h.laws hs o.deref (by simpa using o1) ?_) fun r hr => hk r (by rwa [deref_val, o2] at hr)
  rwa [deref_val, o2, onCells, List.length_map, (cells_facts hl.ok).1]
theorem parts_blocks (n : Usize) {minus} (hm : C.Is minus (-1)) (hs : Fixed C s y f) (hb : y.terms.length + 32 * l.2.1.count.val < 2 ^ 56) :
    folds.add_parts I s v.P (l.2.1, l.2.1.parts.deref) (n, minus) (w, a) ⦃ r => Fixed C r
      ⟨y.terms ++ (l.2.1.parts.val.filter fun x => (node v.P x.val).slot.val = n.val).flatMap (onCells C l (-1)), y.constant⟩ f ⦄ := by
  have := parts_lt hl.ok
  have len : ∀ x, (onCells C l (-1) x).length = l.2.1.count.val := fun x => by rw [onCells, List.length_map, (cells_facts hl.ok).1]
  unfold folds.add_parts folds.add_parts_loop
  rw [flat_if]
  refine sum_loop l.2.1.parts.val (fun x => if (node v.P x.val).slot.val = n.val then onCells C l (-1) x else []) (fun c _ => c)
    (fun _ x y => Fixed C x y f) _ _ _ _ y (by simp) hs ?_ ?_ ?_
  · have := (flatMap_le (n := l.2.1.count.val) (g := fun x => if (node v.P x.val).slot.val = n.val then onCells C l (-1) x else [])
      fun x _ => by split <;> simp [len]).trans (Nat.mul_le_mul_right _ this.le)
    omega
  · intro k it it' x y hk e h1 hb
    obtain ⟨_, ek, rfl⟩ := spec_imp_exists (Slice.index_usize_spec l.2.1.parts.deref k (by simpa using hk))
    simp only [folds.add_parts_loop.body, e, bind_tc_ok, uncurry_apply_pair, ek, deref_val, alloc.vec.Vec.index_slice_index]
    refine spec_bind (node_at _ (hl.ok.2.2.1 _ (List.getElem_mem hk)).1.1) fun m em => ?_
    simp only [em, UScalar.eq_equiv]
    split
    · next c => exact add_cells h hl hw a hf hp _ ⟨rfl, rfl, rfl⟩ _ hm h1 (by rwa [if_pos c, len] at hb) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simpa using h1⟩
  · intro it it' x e h1
    simp only [folds.add_parts_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [foldl_same] at h1⟩
theorem add_own_spec (hi : l.2.1 ∈ v.P.lines.val) (hn : l.2.1.slot ≠ none) {minus} (hm : C.Is minus (-1)) (hs : Fixed C s y f)
    (hb : y.terms.length + 2 * l.2.1.count.val < 2 ^ 56) : folds.add_own I s u l.2.1 minus (w, a) ⦃ r => Fixed C r ⟨y.terms ++
      (l.2.1.form.linear.toList.flatMap (onCells C l (-1)) ++ l.2.1.wire.toList.flatMap (onCells C l 1)), y.constant + replyTerm C v l⟩ f ⦄ := by
  have len : ∀ z x, (onCells C l z x).length = l.2.1.count.val := fun z x => by rw [onCells, List.length_map, (cells_facts hl.ok).1]
  unfold folds.add_own
  refine spec_bind (Pₘ := fun r => Fixed C r.1 ⟨y.terms ++ l.2.1.form.linear.toList.flatMap (onCells C l (-1)), y.constant⟩ f) ?_ ?_
  · cases l.2.1.form.linear with
    | none => exact (spec_ok _).2 (by simpa using hs)
    | some x => exact add_cells h hl hw a hf hp _ ⟨rfl, rfl, rfl⟩ _ hm hs (by omega) fun r hr => (spec_ok _).2 (by simpa using hr)
  rintro ⟨s1, o⟩ h1
  have b1 : (l.2.1.form.linear.toList.flatMap (onCells C l (-1))).length ≤ l.2.1.count.val := by cases l.2.1.form.linear <;> simp [len]
  have b2 : (l.2.1.wire.toList.flatMap (onCells C l 1)).length ≤ l.2.1.count.val := by cases l.2.1.wire <;> simp [len]
  simp only [uncurry_apply_pair]
  refine spec_bind (Pₘ := fun r => Fixed C r.1 ⟨y.terms ++ (l.2.1.form.linear.toList.flatMap (onCells C l (-1)) ++
    l.2.1.wire.toList.flatMap (onCells C l 1)), y.constant⟩ f) ?_ ?_
  · cases l.2.1.wire with
    | none => exact (spec_ok _).2 (by simpa using h1)
    | some x =>
      refine spec_bind h.laws.one fun t ht => add_cells h hl hw a hf hp _ (by exact ⟨rfl, rfl, rfl⟩) _ ht h1 ?_ fun r hr => (spec_ok _).2 (by simpa using hr)
      simp only [List.length_append]; omega
  rintro ⟨s2, o1⟩ h2
  simp only [uncurry_apply_pair, replyTerm]
  cases e : l.2.1.public with
  | none => exact (spec_ok _).2 (by simpa using h2)
  | some p =>
    have rep : Slots.Replied v.P p.val l.2.1.ring l.2.1.count.val := by
      obtain ⟨-, -, -, k⟩ := hl.ok
      obtain ⟨n, en⟩ := Option.ne_none_iff_exists'.1 hn
      rw [en] at k
      exact k.2.2.2.2 p e
    refine spec_bind h.laws.one fun t ht => spec_bind (blocks_spec h.words h.laws hl _ (by exact ⟨rfl, rfl, rfl⟩) _ ht hw a hf hp) fun o ⟨o1, o2⟩ => ?_
    refine spec_mono (add_reply_spec h h2 (by simp only [List.length_append]; omega) _ p hl.ring hl.count rep (h.facts.values _ hi p e) o.deref
      (by simpa using o1)) fun r hr => ?_
    simpa only [deref_val, o2, onCells, List.map_map, Function.comp_def, one_mul, laneNo, Option.elim] using hr
theorem add_line_spec (hi : l.2.1 ∈ v.P.lines.val) (n : Usize) {minus} (hm : C.Is minus (-1)) (hs : Fixed C s y f)
    (hb : y.terms.length + 34 * l.2.1.count.val < 2 ^ 56) : folds.add_line I s u l.2.1 (n, minus) (w, a) ⦃ r => Fixed C r
      ⟨y.terms ++ lineTerms C v n.val l, y.constant + if l.2.1.slot ≠ none ∧ inSlot n.val l.2 then replyTerm C v l else 0⟩ f ⦄ := by
  have c0 := hl.ok.1
  unfold folds.add_line folds.across lineTerms
  simp only [uncurry_apply_pair, core.option.Option.is_none, h.sees.1]
  cases e : l.2.1.slot with
  | none =>
    obtain ⟨-, -, -, k⟩ := hl.ok
    rw [e] at k
    obtain ⟨-, -, -, -, -, x, ex, -⟩ := k
    have ex : l.2.1.form.linear = some x := ex
    have lw : 0 < w.val.length := by
      rw [Are.length hw]
      exact hl.kind.elim (fun k => c0.trans_le k.2.2.2.2) fun k => absurd e k.2.2.1
    simp only [Option.isNone, if_true, bind_tc_ok, ex]
    refine spec_bind (slice_is hw 0#usize lw) fun t ht => spec_bind (h.laws.whole.times' hm ht) fun t1 h1 => ?_
    exact spec_mono (hs.lane h.words h.laws x n h1 (by omega)) fun r hr => by simpa using hr
  | some m =>
    simp only [Option.isNone, Bool.false_eq_true, if_false, bind_tc_ok, reduceCtorEq, ne_eq, not_false_eq_true, true_and, inSlot, e, Option.elim,
      beq_iff_eq]
    refine spec_bind (parts_blocks h hl hw a hf hp n hm hs (by omega)) fun s1 h1 => ?_
    refine spec_bind (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec _ (fun _ _ => rfl) _ _) fun c ec => ?_
    simp only [ec, decide_eq_true_eq, Option.some.injEq, UScalar.eq_equiv]
    split
    · have := (flatMap_le (l := l.2.1.parts.val.filter fun x => (node v.P x.val).slot.val = n.val) (g := onCells C l (-1)) fun x _ => by
        rw [onCells, List.length_map, (cells_facts hl.ok).1]).trans (Nat.mul_le_mul_right _ ((List.length_filter_le ..).trans (parts_lt hl.ok).le))
      exact spec_mono (add_own_spec h hl hw a hf hp hi (by simp [e]) hm h1 (by simp only [List.length_append]; omega)) fun r hr => by
        rwa [List.append_assoc] at hr
    · exact (spec_ok _).2 (by simpa using h1)
end
theorem lineTerms_ok (h : On C I u v.toSeen) {l} (hl : AtLine C v.P l) {n : ℕ} (hn : n < v.P.terms.slots.val) :
    (lineTerms C v n l).length ≤ 34 * l.2.1.count.val ∧ ∀ x ∈ lineTerms C v n l, Named C v.toSeen x.1 := by
  obtain ⟨c1, c2⟩ := cells_facts (C := C) hl.ok
  obtain ⟨-, -, -, k1, k2, -⟩ := line_sizes h.framed hl.ok
  have c0 := hl.ok.1
  have cls := hl.cls h.laws
  have on : ∀ (m : List Wire) z, (∀ a ∈ m, IsWire v.P a.val l.2.1.ring l.2.1.count.val) →
      (m.flatMap (onCells C l z)).length ≤ m.length * l.2.1.count.val ∧ ∀ x ∈ m.flatMap (onCells C l z), Named C v.toSeen x.1 := fun m z k => by
    refine ⟨flatMap_le fun a _ => by rw [onCells, List.length_map, c1], fun x hx => ?_⟩
    obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact ⟨(k a ha).1, (k a ha).2.2 ▸ c2 i hi, (k a ha).2.1 ▸ cls⟩
  unfold lineTerms
  split
  · next c =>
    simp only [c, if_true] at k1
    refine ⟨by cases l.2.1.form.linear <;> simp; omega, fun x hx => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨w1, w2, w3⟩ := k1 a (Option.mem_toList.1 ha)
    exact ⟨w1, w3 ▸ hn, w2 ▸ cls⟩
  next c =>
  simp only [c, if_false] at k1
  obtain ⟨p1, p2⟩ := on (l.2.1.parts.val.filter fun a => (node v.P a.val).slot.val = n) (-1) fun a ha => (hl.ok.2.2.1 a (List.mem_of_mem_filter ha)).1
  obtain ⟨q1, q2⟩ := on l.2.1.form.linear.toList (-1) fun a ha => k1 a (Option.mem_toList.1 ha)
  obtain ⟨r1, r2⟩ := on l.2.1.wire.toList 1 fun a ha => k2 a (Option.mem_toList.1 ha)
  have p1 := p1.trans (Nat.mul_le_mul_right _ ((List.length_filter_le ..).trans (parts_lt hl.ok).le))
  have q1 := q1.trans (Nat.mul_le_mul_right _ Option.length_toList_le)
  have r1 := r1.trans (Nat.mul_le_mul_right _ Option.length_toList_le)
  split
  · exact ⟨by simp only [List.length_append]; omega, fun x hx => (List.mem_append.1 hx).elim (p2 x) fun hx => (List.mem_append.1 hx).elim (q2 x) (r2 x)⟩
  · exact ⟨by simp only [List.append_nil]; omega, by simpa only [List.append_nil] using p2⟩
/-- Line number k of the test, as the loops read it. -/
theorem line_read (h : OnTest C I u v) {a} (ha : IsPublic C a v) (k : Usize) (hk : k.val < (lines C v).length) :
    ∃ i j, a.rows.lines.index_usize k = ok i ∧ v.P.lines.index_usize i = ok (lines C v)[k.val].2.1 ∧ a.rows.starts.index_usize k = ok j ∧
      j.val ≤ v.w.length ∧ (lines C v)[k.val].2.2 = v.w.drop j.val ∧ (lines C v)[k.val].2.1 = line v.P i.val ∧ i.val ∈ Slots.order v.t := by
  have hk' : k.val < (Slots.order v.t).length := lines_length (C := C) ▸ hk
  obtain ⟨i, e1, e2⟩ := spec_imp_exists (nats_at ha.2.1 k hk')
  obtain ⟨j, e3, e4⟩ := spec_imp_exists (nats_at ha.2.2.1 k (by simpa using hk'))
  have m : i.val ∈ Slots.order v.t := e2 ▸ List.getElem_mem hk'
  obtain ⟨_, e5, rfl⟩ := spec_imp_exists (line_at i (order_line h m).1)
  obtain ⟨⟨_, e⟩, -⟩ := h.test.drawn
  have := ((Slots.weights_facts h.laws.toLaws h.test.test.2.1 e).2.2 _ hk').1
  have e6 := lines_at (C := C) hk'
  simp only [List.getElem_map, List.getElem_range] at e4
  rw [getElem!_pos (Slots.order v.t) k.val hk', ← e2, ← e4, List.getElem?_eq_getElem hk, Option.some.injEq] at e6
  exact ⟨i, j, e1, by rw [e6]; exact e5, e3, by omega, by rw [e6], by rw [e6], m⟩
theorem lines_count (h : OnTest C I u v) : ((lines C v).map (·.2.1.count.val)).sum < cap := by
  have := order_count h
  rw [← Slots.map_order] at this
  simpa [lines, Slots.weighed, Function.comp_def] using this
theorem lines_mem (h : OnTest C I u v) {l} (hl : l ∈ lines C v) : AtLine C v.P l := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
  exact at_line h (List.getElem?_eq_getElem hk)
theorem weights_lt (h : OnTest C I u v) : v.w.length < cap := by
  obtain ⟨⟨_, e⟩, -⟩ := h.test.drawn
  exact (Slots.weights_facts h.laws.toLaws h.test.test.2.1 e).2.1

theorem claim_spec (h : OnTest C I u v) {a} (ha : IsPublic C a v) (s : Usize) (hs : s.val < v.P.terms.slots.val) :
    folds.claim I u a.rows s ⦃ r => IsSum C r (claim C v s.val) ∧ (claim C v s.val).Ok C v.toSeen ⦄ := by
  obtain ⟨z, hz, zero⟩ := h.laws.whole.zero
  obtain ⟨⟨pk, hpk, epk⟩, p0, p8⟩ := h.laws.pack
  have := cap_eq
  have um := umax h.words
  have wl := weights_lt h
  have lw : a.rows.weights.val.length = v.w.length := Are.length ha.2.2.2.1
  have e : claim C v s.val = ⟨(lines C v).flatMap (lineTerms C v s.val),
      (lines C v).foldl (fun c l => c + if l.2.1.slot ≠ none ∧ inSlot s.val l.2 then replyTerm C v l else 0) 0⟩ := by
    rw [foldl_sum, zero_add, claim, sum_filter']
    simp only [decide_eq_true_eq]; rfl
  have big : ((lines C v).flatMap (lineTerms C v s.val)).length ≤ 34 * cap := by
    rw [List.length_flatMap]
    refine (List.sum_le_sum fun l hl => (lineTerms_ok h.toOn (lines_mem h hl) hs).1).trans ?_
    rw [List.sum_map_mul_left]
    exact Nat.mul_le_mul_left _ (lines_count h).le
  unfold folds.claim folds.claim_loop0 folds.claim_loop1
  simp only [hz, hpk, bind_tc_ok]
  refine spec_bind (sum_new h.words h.laws) fun out ⟨ho, t0⟩ => spec_bind h.laws.one fun t ht => spec_bind (h.laws.whole.minus' zero ht) fun minus hm => ?_
  rw [zero_sub] at hm
  refine spec_bind (index_loop _ (fun k x => x = { out with table := x.table } ∧ C.Are x.table.val ((List.range k).map (C.basis ^ ·)))
    (fun x => x = { out with table := x.table } ∧ C.Are x.table.val ((List.range C.pack).map (C.basis ^ ·))) _ pk out (by simp) ⟨rfl, t0 ▸ are_nil⟩ ?_ ?_) ?_
  · intro k it it' x hk e ⟨h1, h2⟩
    have : x.table.val.length = k.val := by simpa using Are.length h2
    simp only [folds.claim_loop0.body, e, bind_tc_ok]
    refine spec_bind (h.laws.power k (by omega)) fun c hc => spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun x' ex => (spec_ok _).2 ⟨_, rfl, by rw [h1], ?_⟩
    rw [ex, List.range_succ, List.map_append]
    exact Are.push h2 hc
  · intro it it' x e h1
    simp only [folds.claim_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, epk ▸ h1⟩
  intro o1 ⟨e1, h1⟩
  have l1 : o1.table.val.length = C.pack := by simpa using Are.length h1
  refine spec_bind (extend_spec' _ h.laws.whole.clone _ _ (by simp; omega)) fun tb et => ?_
  have ht : C.Are tb.val ((List.range C.pack).map (C.basis ^ ·) ++ v.w) := et ▸ Are.append h1 (by rw [deref_val]; exact ha.2.2.2.1)
  set f := (List.range C.pack).map (C.basis ^ ·) ++ v.w with ef
  have lf : f.length < 2 ^ 58 := by simp [ef]; omega
  have hp : C.pack ≤ f.length ∧ ∀ i < C.pack, f.getD i 0 = C.basis ^ i :=
    ⟨by simp [ef], fun i hi => by rw [ef, List.getD_append _ _ _ _ (by simpa), getD_range_map, if_pos hi]⟩
  refine sum_loop (lines C v) (lineTerms C v s.val) (fun c l => c + if l.2.1.slot ≠ none ∧ inSlot s.val l.2 then replyTerm C v l else 0)
    (fun k x y => Fixed C x y f ∧ y.terms.length ≤ 34 * before (lines C v) (·.2.1.count.val) k) _ _ _ _ ⟨[], 0⟩ (by rw [len_nats ha.2.1, lines_length])
    ⟨⟨by rw [e1]; exact ho.fill tb ht lf, ht.2⟩, by simp⟩ (by simp only [List.length_nil]; omega) ?_ ?_
  · intro k it it' x y hk e ⟨h1, h2⟩ _
    obtain ⟨i, j, r1, r2, r3, r4, r5, r6, r7⟩ := line_read h ha k hk
    have al := lines_mem h (List.getElem_mem hk)
    have nx := before_succ (lines C v) (·.2.1.count.val) hk
    have := (before_le_sum (lines C v) (·.2.1.count.val) (k.val + 1)).trans_lt (lines_count h)
    simp only [folds.claim_loop1.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, h.sees.1, r1, r2, r3, hpk]
    refine spec_bind (Proof.Trace.from_spec _ j (by omega)) fun w ew => spec_bind (add_ok h.words pk j (by omega)) fun m em => ?_
    have := add_line_spec (u := u) h.toOn al (w := w) (by rw [ew, r5]; exact Are.drop ha.2.2.2.1 _) m
      (by rw [em, epk, r5]; simpa using holds_drop _ v.w r4 lf) hp (r6 ▸ by rw [line, getElem!_pos v.P.lines.val _ (order_line h r7).1]; exact List.getElem_mem _)
      s hm h1 (by omega)
    rw [← h.sees.1]
    refine spec_bind this fun r hr => (spec_ok _).2 ⟨_, rfl, hr, ?_⟩
    have := (lineTerms_ok h.toOn al hs).1
    simp only [List.length_append]; omega
  · intro it it' x e' ⟨h1, _⟩
    simp only [folds.claim_loop1.body, e', bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, e ▸ h1.1.1, e ▸ ⟨by dsimp only; omega, fun x hx => ?_⟩⟩
    obtain ⟨l, l1, l2⟩ := List.mem_flatMap.1 hx
    exact (lineTerms_ok h.toOn (lines_mem h l1) hs).2 x l2

end Refine.SeedEngineFirm.Dispute
