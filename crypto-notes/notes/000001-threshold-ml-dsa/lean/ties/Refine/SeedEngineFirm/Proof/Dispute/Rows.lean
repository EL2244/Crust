import Refine.SeedEngineFirm.Proof.Dispute.RowSums
import Refine.SeedEngineFirm.Proof.Dispute.Sums
import Refine.SeedEngineFirm.Proof.Slots.Levels
/-! # The terms on ranges of rows -/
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

variable {L : Line} {w : Slice T} {f : List R}
theorem add_row_spec (h : On C I u b) (hs : Stands b.P u.store b.x) (ok : Slots.LineOk b.P L) (r : L.ring = C.whole) (i : Usize) (hi : i.val < L.count.val)
    (t : ∀ a ∈ reads b.P L i.val, (b.x.points a.1).There) {c y} (hc : C.Is c y) (o : Slice T) {g} (ho : Tally C.good C.el o.val b.P.terms.slots.val g) :
    rows.add_row I u L i c o ⦃ r => Tally C.good C.el r.val b.P.terms.slots.val fun s => g s + y * rowAt C b.P b.x L i.val s ⦄ := by
  have hP := h.framed
  have W := h.words
  have big := umax W
  have wh : IsWhole L.ring := r ▸ h.laws.shape.2.2.2.2.2.2.2.1
  obtain ⟨-, -, s3, -, -, s6, -⟩ := line_sizes hP ok
  have mem := reads_mem hP ok hi
  have := pairs_le hP ok i.val
  have := linear_le hP ok i.val
  have len : (reads b.P L i.val).length < 2 ^ 40 := by rw [reads, List.length_append, both_length, List.length_map]; omega
  unfold rows.add_row
  rw [h.sees.1]
  refine spec_bind (reads_on W hP ok i hi) fun d hd => ?_
  simp only [lift, bind_tc_ok]
  generalize es : core.option.Option.unwrap_or L.slot 0#usize = s
  have es : s.val = L.slot.elim 0 (·.val) := es ▸ unwrap_val _
  refine spec_bind (Batch.Proof.list_loop d.lanes.val _ (fun l (a : alloc.vec.Vec (sums.Value T)) => List.Forall₂ (IsValue C True) a.val
    (l.map fun a => C.lane L.ring (b.x.points a.1.val) a.2.val)) (fun a => List.Forall₂ (IsValue C True) a.val
    (d.lanes.val.map fun a => C.lane L.ring (b.x.points a.1.val) a.2.val)) _ _ (by simp) (by simp) ?_ ?_) fun a ha => ?_
  · intro k it it' a hk e ha _
    have m : (d.lanes.val[k.val].1.val, d.lanes.val[k.val].2.val) ∈ reads b.P L i.val := hd.1 ▸ List.mem_map_of_mem (List.getElem_mem hk)
    obtain ⟨m1, m2, m3⟩ := mem _ m
    have l1 := ha.length_eq
    have l2 := congrArg List.length hd.1
    simp only [List.length_map, List.length_take] at l1 l2
    simp only [rows.add_row_loop0.body, e, bind_tc_ok]
    step as ⟨p1, p2, ep⟩
    rw [← ep] at m m1 m2 m3 ⊢
    refine spec_bind (point_is hs p1 m1) fun z hz => spec_bind (h.laws.whole.of _ _ _ z _ (r ▸ m2 ▸ hz) (t _ m)) fun l hl => ?_
    step as ⟨q1, q2, eq⟩
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ep.trans eq.symm)
    refine spec_bind (slice_is hl.1 p2 (hl.2 ▸ m3)) fun x hx => ?_
    simp only [sums.Value.impl.whole, bind_tc_ok]
    step as ⟨a', ha'⟩
    refine ⟨_, rfl, ?_⟩
    rw [ha', List.map_append]
    exact List.rel_append ha (.cons ⟨by simpa [Dead.lane, wh, Field.Is, Is] using hx, by simp [nats]⟩ .nil)
  · intro it it' a e ha
    simp only [rows.add_row_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ha⟩
  have ey : (d.lanes.val.map fun a => C.lane L.ring (b.x.points a.1.val) a.2.val) =
      (reads b.P L i.val).map fun a => C.lane L.ring (b.x.points a.1) a.2 := by rw [← hd.1, List.map_map]; rfl
  rw [ey] at ha
  refine spec_bind (parts_on W h.laws hP ok hd (c := a.deref) (by rw [deref_val]; exact ha) (by simp)) fun row hr => ?_
  have := hr.1
  refine spec_bind (Pₘ := fun r1 : alloc.vec.Vec (sums.Value T) => Vals C True r1.val b.P.terms.slots.val (rowAt C b.P b.x L i.val)) ?_ fun r1 g1 => ?_
  · cases e : L.public with
    | none => exact (spec_ok _).2 (by unfold rowAt; simpa [e] using hr)
    | some p =>
      have g := s6 p e
      dsimp only
      step as ⟨z, hz⟩
      have g := g.shown (by rw [r]; intro k; exact (k ▸ h.laws.shape.2.2.2.2.2.2.2.1 :))
      refine spec_bind (public_is hs p g.1 g.2.2.2) fun y hy => ?_
      refine spec_bind (h.laws.whole.of _ _ _ y _ (r ▸ g.2.1 ▸ hy) (h.facts.shown _ g.1)) fun l hl => ?_
      refine spec_bind (slice_is hl.1 i (by rw [hl.2, g.2.2.1]; exact hi)) fun x hx => ?_
      have vz := hz ▸ hr.2 s.val (by omega)
      refine spec_bind (h.laws.whole.minus' vz.1 hx) fun x1 g1 => ?_
      step as ⟨z2, bk, hz2, hbk⟩
      subst hbk
      simp only [alloc.vec.Vec.set_val_eq]
      refine hr.set ⟨?_, by simpa [hz2, ← hz] using vz.2⟩ fun j k => by simp [rowAt, ← es, Ne.symm k]
      simpa [rowAt, ← es, e, Dead.lane, wh, Field.Is, Is] using g1
  refine index_loop _ (fun k r => Tally C.good C.el r.val b.P.terms.slots.val fun s => g s + if s < k then y * rowAt C b.P b.x L i.val s else 0) _ _ _ o
    (by simp) (by simpa using ho) ?_ ?_
  · intro k it it' r hk e hr
    have hk : k.val < b.P.terms.slots.val := by simpa [ho.1] using hk
    have := g1.1
    simp only [rows.add_row_loop1.body, e, bind_tc_ok]
    refine spec_bind (hr.read k hk) fun x hx => ?_
    step as ⟨z, hz⟩
    refine spec_bind (h.laws.whole.times' hc (hz ▸ g1.2 k.val (by omega)).1) fun x1 g2 => spec_bind (h.laws.whole.plus' hx g2) fun x2 g3 => ?_
    refine spec_bind (hr.write k hk g3) fun r' g4 => (spec_ok _).2 ⟨_, rfl, g4.congr fun j _ => ?_⟩
    by_cases c : k.val = j
    · subst c; simp
    · simp only [if_neg c, add_zero]; exact congrArg _ (if_congr (by omega) rfl rfl)
  · intro it it' r e hr
    simp only [rows.add_row_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr.congr fun j hj => by rw [if_pos (by simpa [ho.1] using hj)]⟩
theorem add_rows_spec (h : On C I u b) (hs : Stands b.P u.store b.x) (ok : Slots.LineOk b.P L) (r : L.ring = C.whole) (hw : C.Are w.val f)
    (hl : L.count.val ≤ f.length) (t : ∀ i < L.count.val, ∀ a ∈ reads b.P L i, (b.x.points a.1).There) (p z : Usize) (h1 : p.val ≤ z.val)
    (h2 : z.val ≤ L.count.val) (o : Slice T) {g} (ho : Tally C.good C.el o.val b.P.terms.slots.val g) : rows.add_rows I u L w (p, z) o ⦃ r =>
      Tally C.good C.el r.val b.P.terms.slots.val fun s => g s + ∑ i ∈ Ico p.val z.val, f.getD i 0 * rowAt C b.P b.x L i s ⦄ := by
  refine index_loop _ (fun k r => p.val ≤ k ∧ Tally C.good C.el r.val b.P.terms.slots.val fun s =>
    g s + ∑ i ∈ Ico p.val k, f.getD i 0 * rowAt C b.P b.x L i s) _ _ _ o h1 ⟨le_rfl, by simpa using ho⟩ ?_ ?_
  · rintro k it it' a hk e ⟨k1, ha⟩
    simp only [rows.add_rows_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_is hw k (by rw [Are.length hw]; omega)) fun c hc => ?_
    refine spec_bind (add_row_spec h hs ok r k (by omega) (t _ (by omega)) hc a ha) fun a' g => (spec_ok _).2 ⟨_, rfl, by omega, g.congr fun j _ => ?_⟩
    rw [sum_Ico_succ_top k1, add_assoc]
  · rintro it it' r e ⟨-, hr⟩
    simp only [rows.add_rows_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩

theorem row_there (h : OnTest C I u v) (hk : Kept v) {i} (hi : i ∈ Slots.order v.t) {K} (a : AtLine C v.P (K, line v.P i, f))
    (sl : (line v.P i).slot ≠ none) : RowThere v.P v.x (line v.P i) := by
  have t := hk.1 i hi 0 a.ok.1
  simp only [reads, (linear_eq _ _ _).1, pairs_eq, if_neg sl, List.flatMap_append, List.forall_mem_append, List.forall_mem_flatMap,
    List.forall_mem_map, Option.mem_toList] at t
  obtain ⟨⟨t1, -⟩, ⟨t2, t3⟩, t4⟩ := t
  refine ⟨h.framed, a.ok, a.star, sl, a.count, fun w m => ?_, t4, fun p m => ?_,
    h.facts.values _ (line_eq (order_line h hi).1 ▸ List.getElem_mem _), t3, hk.2.1 i hi⟩
  · simp only [formWires, List.mem_append, List.mem_flatMap, List.mem_map, Option.mem_toList] at m
    rcases m with ⟨p, m, e⟩ | ⟨p, m, rfl⟩
    · rcases List.mem_pair.1 e with rfl | rfl
      exacts [t1 p m (_, 0) (by simp), t1 p m (_, 0) (by simp)]
    · exact t2 p m 0 (by simp)
  · exact h.facts.shown _ ((line_sizes h.framed a.ok).2.2.2.2.2.1 p m).1
/-- The points that are kept are those of the line whose number is kept. -/
def KeptOk (C : Dead R T) (v : View R) (kept : Usize × store.Data) : Prop := kept.1.val < (Slots.order v.t).length →
  let L := line v.P (Slots.order v.t)[kept.1.val]!; Pointed C v.P L.count.val kept.2 (ownBy C.lanes v.x L)
/-- Row a with its factor, in slot s. -/
def weighedAt (C : Dead R T) (v : View R) (s : ℕ) (a : ℕ × ℕ) : R :=
  (lines C v)[a.1]?.elim 0 fun l => factor C l a.2 * rowAt C v.P v.x l.2.1 a.2 s
variable (h : OnTest C I u v) (hs : Stored u.store v.toSeen) (hk : Kept v) {a : asks.Public T} (ha : IsPublic C a v)
include h hs hk ha
theorem add_spec (k p z : Usize) (lt : k.val < (Slots.order v.t).length) (h1 : p.val ≤ z.val)
    (h2 : z.val ≤ (line v.P (Slots.order v.t)[k.val]!).count.val) (kept) (ok : KeptOk C v kept) (o : Slice T) {g}
    (ho : Tally C.good C.el o.val v.P.terms.slots.val g) : rows.Rows.add I a.rows u k (p, z) kept o ⦃ kept' r => KeptOk C v kept' ∧
      Tally C.good C.el r.val v.P.terms.slots.val fun s => g s + ∑ i ∈ Ico p.val z.val, weighedAt C v s (k.val, i) ⦄ := by
  have e := lines_at (C := C) lt
  have al := at_line h e
  have m := Slots.order_mem lt
  have pl : u.plan = v.P := h.sees.1
  obtain ⟨⟨j, ew⟩, -⟩ := h.test.drawn
  have wl := (Slots.weights_facts h.laws.toLaws h.test.test.2.1 ew).2.2 _ lt
  unfold rows.Rows.add
  simp only [alloc.vec.Vec.index_slice_index, weighedAt, e, Option.elim_some]
  refine spec_bind (nats_at ha.2.1 k lt) fun i ei => ?_
  rw [← getElem!_pos (Slots.order v.t) _ lt] at ei
  refine spec_bind (pl ▸ line_at i (ei ▸ (order_line h m).1)) fun L eL => spec_bind (nats_at ha.2.2.1 k (by simpa using lt)) fun st es => ?_
  rw [pl, ei] at eL
  simp only [List.getElem_map, List.getElem_range] at es
  have len := Are.length ha.2.2.2.1
  step as ⟨w, hw, _⟩
  have hw : C.Are w.val (v.w.drop (Slots.before C.toField v.P v.t k.val)) := hw ▸ es ▸ Are.drop ha.2.2.2.1 _
  simp only [whole_eq, bind_tc_ok, decide_eq_true_eq, lift]
  have kind := al.kind
  rw [← eL] at al kind h2 ⊢
  dsimp only at kind
  rcases kind with ⟨r, e1, d, -, n⟩ | ⟨r, e1, sl, -⟩
  · rw [if_pos (r ▸ h.laws.shape.2.2.2.2.2.2.2.1)]
    simp only [e1, factor_whole h.laws r d]
    exact spec_bind (add_rows_spec h.toOn hs.1 al.ok r hw n (eL ▸ hk.1 _ m) p z h1 h2 o ho) fun _ g => (spec_ok _).2 ⟨ok, g⟩
  rw [if_neg (h.laws.narrow _ r).1]
  rw [e1] at al ⊢
  have th : RowThere v.P v.x L := eL ▸ row_there h hk m (eL ▸ al) (eL ▸ sl)
  have on : OnRow C I u v.x L w.val _ := ⟨h.words, pl ▸ h.laws, pl ▸ hs.1, pl ▸ th, pl ▸ al, r, hw⟩
  generalize es : core.option.Option.unwrap_or L.slot 0#usize = s
  have es : s.val = L.slot.elim 0 (·.val) := es ▸ unwrap_val _
  have s3 := es ▸ (line_sizes h.framed al.ok).2.2.1
  refine spec_bind (row_parts_spec on p z h1 h2 o (pl ▸ ho)) fun o1 g1 => ?_
  rw [pl] at g1
  refine spec_bind (g1.read s s3) fun t ht => spec_bind (own_rows_spec on k p z h1 h2 kept fun c => ?_) ?_
  · subst c; rw [pl, eL]; exact ok lt
  rintro ⟨t1, kept'⟩ ⟨g2, g3⟩
  refine spec_bind (h.laws.whole.plus' ht g2) fun t2 g4 => spec_bind (g1.write s s3 g4) fun o2 g5 => (spec_ok _).2 ⟨?_, g5.congr fun j _ => ?_⟩
  · rcases g3 with rfl | ⟨c, g3⟩
    · exact ok
    · intro _; rw [c, ← eL, ← pl]; exact g3
  · rw [add_assoc, sum_congr rfl fun i m => congrArg _ (rowAt_small h.laws hs.1 th r ((mem_Ico.1 m).2.trans_le h2) j), ← es]
    simp only [mul_add, sum_add_distrib]
    split <;> simp
theorem range_spec (n p z : Usize) (hn : n.val = v.P.terms.slots.val) (h1 : p.val ≤ z.val) (h2 : z.val ≤ (rows v).length) (kept) (ok : KeptOk C v kept) :
    rows.Rows.range I a.rows u n (p, z) kept ⦃ r kept' => KeptOk C v kept' ∧
      Tally C.good C.el r.val v.P.terms.slots.val fun s => ((range' (rows v) p.val z.val).map (weighedAt C v s)).sum ⦄ := by
  obtain ⟨o, ho, zero⟩ := h.laws.whole.zero
  simp only [rows.Rows.range, uncurry_apply_pair, ho, bind_tc_ok]
  refine spec_bind (fromElem_spec _ o (h.laws.whole.clone o) n) fun o1 e1 => ?_
  refine loop.spec_decr_nat (fun x => z.val - x.2.2.val) (fun x => p.val ≤ x.2.2.val ∧ x.2.2.val ≤ z.val ∧ KeptOk C v x.1 ∧
    Tally C.good C.el x.2.1.val v.P.terms.slots.val fun s => ((range' (rows v) p.val x.2.2.val).map (weighedAt C v s)).sum) _ _ _ ?_
    ⟨le_rfl, h1, ok, by simp [e1, hn], fun c m => (are_replicate zero _).1 c (e1 ▸ m), ?_⟩
  · rintro ⟨kp, y, c⟩ ⟨g1, g2, g3, g4⟩
    dsimp only at g1 g2 g3 g4
    simp only [rows.Rows.range_loop.body, alloc.vec.Vec.index_slice_index]
    split
    swap
    · next q => exact (spec_ok _).2 ⟨g3, by rwa [show z.val = c.val by scalar_tac]⟩
    next q =>
    have q : c.val < z.val := by scalar_tac
    refine spec_bind (find_on ha c (by omega)) ?_
    rintro ⟨k, i⟩ ⟨k1, k2, k3⟩
    have := (Slots.order_lt h.test.test.2.1)
    have big := umax h.words
    rw [cap_eq] at this
    step as ⟨k', e'⟩
    refine spec_bind (before_at ha k' (by omega)) fun x ex => spec_bind (lower_spec z x) fun e ee => spec_bind (before_at ha k k1.le) fun x0 e0 => ?_
    rw [e'] at ex
    step as ⟨d, ed⟩
    have sc := rowsTo_succ k1
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
    refine spec_bind (add_spec h hs hk ha k i d k1 (by omega) (by omega) kp g3 y.slice g4) ?_
    rintro ⟨kp', y'⟩ ⟨q1, q2⟩
    refine (spec_ok _).2 ⟨show p.val ≤ e.val by omega, show e.val ≤ z.val by omega, q1, q2.congr fun s _ => ?_, show z.val - e.val < z.val - c.val by omega⟩
    rw [range'_append _ g1 (show c.val ≤ e.val by omega), List.map_append, List.sum_append, sum_Ico_eq_sum_range, ← sum_range' fun j => weighedAt C v s (k.val, j)]
    congr 2
    refine List.ext_getElem? fun j => ?_
    by_cases lt : j < d.val - i.val
    · simp only [range', List.getElem?_map, List.getElem?_take, List.getElem?_drop, if_pos (show j < e.val - c.val by omega), List.getElem?_range' lt]
      rw [k2, add_assoc, rows_at k1 (show i.val + j < _ by omega)]
      simp
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp [range']; omega)]
  · intro s _
    simp [e1, zero.2, range'_nil]
omit h hs hk ha

/-- The term on a range of rows under factors by slot. -/
def termBy (C : Dead R T) (v : View R) (f : List R) (r : ℕ × ℕ) : R := ((range' (rows v) r.1 r.2).map fun a => (lines C v)[a.1]?.elim 0 fun l =>
  factor C l a.2 * rowTerm C v l.2.1 a.2 ((reads v.P l.2.1 a.2).map fun b => C.lane l.2.1.ring (v.x.points b.1) b.2) f).sum
theorem termBy_eq (f : List R) (r : ℕ × ℕ) :
    termBy C v f r = ∑ s ∈ range f.length, f.getD s 0 * ((range' (rows v) r.1 r.2).map (weighedAt C v s)).sum := by
  unfold termBy
  induction range' (rows v) r.1 r.2 with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add, sum_add_distrib, weighedAt]
    congr 1
    cases (lines C v)[a.1]? with
    | none => simp
    | some l =>
      simp only [Option.elim_some, rowTerm, Slots.sum_mapIdx, mul_sum]
      refine sum_congr rfl fun s m => ?_
      rw [List.getD_eq_getElem _ _ (mem_range.1 m), List.getElem?_eq_getElem (mem_range.1 m), Option.elim_some, rowAt]; ring
theorem rows_terms (h : OnTest C I u v) (hs : Stored u.store v.toSeen) (hk : Kept v) {a} (ha : IsPublic C a v) (cuts : Slice Usize) {f : Slice T} {y}
    (hf : C.Are f.val y) (hl : y.length = v.P.terms.slots.val) (h0 : cuts.val ≠ []) (hc : (nats cuts.val).Pairwise (· ≤ ·))
    (he : ∀ n ∈ nats cuts.val, n ≤ (rows v).length) :
    rows.Rows.terms I a.rows u cuts f ⦃ r => C.Are r.val ((between (nats cuts.val)).map (termBy C v y)) ⦄ := by
  have pos := List.length_pos_iff.2 h0
  have fl := Are.length hf
  have cl := cuts.property
  unfold rows.Rows.terms
  step as ⟨n, hn⟩
  have bl : (between (nats cuts.val)).length = n.val := by simp [between] at hn ⊢; omega
  refine index_loop _ (fun k (x : alloc.vec.Vec T × Usize × store.Data) => KeptOk C v x.2 ∧
    C.Are x.1.val (((between (nats cuts.val)).take k).map (termBy C v y))) _ _ _ _ (by simp)
    ⟨fun c => ?_, are_nil⟩ ?_ ?_
  · have := Slots.order_lt h.test.test.2.1
    have big := umax h.words
    rw [cap_eq] at this
    simp at c; omega
  · rintro k it it' ⟨o, kp⟩ lt e ⟨g1, g2⟩
    have ol := Are.length g2
    simp only [List.length_map, List.length_take] at ol
    simp at hn
    simp only [rows.Rows.terms_loop.body, e, bind_tc_ok]
    step as ⟨p, ep⟩
    step as ⟨k', e'⟩
    step as ⟨z, ez⟩
    have eb : (between (nats cuts.val))[k.val]'(by omega) = (p.val, z.val) := by simp [between, nats, ep, ez, e']
    have le : p.val ≤ z.val := by
      have := List.pairwise_iff_getElem.1 hc k.val k'.val (by simp; omega) (by simp; omega) (by omega)
      simpa [nats, ep, ez] using this
    refine spec_bind (range_spec h hs hk ha _ p z (by simp; omega) le (he _ (ez ▸ List.mem_map_of_mem (List.getElem_mem _))) kp g1) ?_
    rintro ⟨r, kp'⟩ ⟨q1, q2⟩
    refine spec_bind (h.laws.whole.dot' (b := r.deref) hf (by simpa using are_self q2.2.1) (by simp [q2.1]; omega)) fun t ht => ?_
    step as ⟨o', eo⟩
    refine ⟨_, rfl, q1, ?_⟩
    rw [eo, List.take_succ_eq_append_getElem (by omega), List.map_append, eb]
    refine Are.push g2 ⟨ht.1, ht.2.trans ?_⟩
    rw [termBy_eq, dot_getD _ _ (min_le_left ..)]
    exact sum_congr rfl fun s m => congrArg _ (q2.2.2 s (hl ▸ mem_range.1 m))
  · rintro it it' ⟨o, kp⟩ e ⟨-, g⟩
    simp only [rows.Rows.terms_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [← bl, List.take_length] at g⟩

end Refine.SeedEngineFirm.Dispute
