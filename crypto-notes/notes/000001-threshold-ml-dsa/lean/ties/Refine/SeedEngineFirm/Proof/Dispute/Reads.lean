import Refine.SeedEngineFirm.Proof.Dispute.Cache
import Refine.SeedEngine.Proof.Dot.Entry
import Refine.SeedEngine.Proof.Check.BatchLoops
/-! # The lanes that a row reads -/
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

/-- r lists the lanes of row i of a line. -/
def IsReads (P : Plan) (L : Line) (i : ℕ) (r : rows.Reads) : Prop := r.lanes.val.map (fun a => (a.1.val, a.2.val)) = reads P L i ∧
  r.pairs.val = (pairs P L i).length ∧ r.linear.val.map (fun a => (a.1, a.2.val)) = (linear P L i).map (·.2)
/-- Lanes and linear parts as numbers. -/
abbrev laneList (l : alloc.vec.Vec (Wire × Usize)) : List (ℕ × ℕ) := l.val.map fun a => (a.1.val, a.2.val)
abbrev signsOf (l : alloc.vec.Vec (Bool × Usize)) : List (Bool × ℕ) := l.val.map fun a => (a.1, a.2.val)
/-- The two lanes of a pair. -/
abbrev both2 (p : (ℕ × ℕ) × ℕ × ℕ) : List (ℕ × ℕ) := [p.1, p.2]
theorem both_length (l : List ((ℕ × ℕ) × ℕ × ℕ)) : (l.flatMap both2).length = 2 * l.length := by
  simp [List.length_flatMap, List.map_const', mul_comm]

theorem products_loop (W : Words64) (l : alloc.vec.Vec (Wire × Wire)) (i n : Usize) (hn : n.val = l.val.length) (hl : l.val.length < cap)
    (o : alloc.vec.Vec (Wire × Usize)) (ho : o.val = []) : rows.reads_loop0 ⟨0#usize, n⟩ l i o ⦃ r =>
      laneList r = (l.val.map fun p => ((p.1.val, i.val), p.2.val, i.val)).flatMap both2 ⦄ := by
  have big := umax W
  rw [cap_eq] at hl
  refine Batch.Proof.list_loop l.val _ (fun m s => laneList s = (m.map fun p => ((p.1.val, i.val), p.2.val, i.val)).flatMap both2) _ n o hn
    (by simp [laneList, ho]) ?_ ?_
  · intro k it it' s hk e h sub
    have len : s.val.length = 2 * k.val := by
      have := congrArg List.length h
      rw [both_length] at this
      simpa [Nat.min_eq_left hk.le] using this
    simp only [rows.reads_loop0.body, e, bind_tc_ok]
    step as ⟨a, a2, ha⟩
    step as ⟨s1, h1⟩
    step as ⟨a1, a', ha'⟩
    step as ⟨s2, h2⟩
    refine ⟨_, rfl, ?_⟩
    simp only [laneList, h2, h1, List.map_append, List.flatMap_append, ← h, ← ha]
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ha.trans ha'.symm)
    simp
  · intro it it' s e h
    simp only [rows.reads_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

/-- The pair of term b of lane i of a dot. -/
def dotPair (P : Plan) (d : Dot) (i b : ℕ) : Option ((ℕ × ℕ) × ℕ × ℕ) :=
  let o := d.outer.val; let e := i / o
  let entry (u : program.View) (r b : ℕ) := (Batch.entryOf u ((node P u.wire.val).count.val / o) r b).map fun k => (u.wire.val, k * o + i % o)
  (entry d.left (e / d.cols.val) b).bind fun y => (entry d.right (e % d.cols.val) b).map (y, ·)
theorem pairs_eq (P : Plan) (L : Line) (i : ℕ) : pairs P L i = L.form.products.val.map (fun p => ((p.1.val, i), p.2.val, i)) ++
    L.dot.toList.flatMap fun d => (List.range d.inner.val).filterMap (dotPair P d i) := rfl
theorem entryOf_lt {u : program.View} {c i b k : ℕ} (h : Batch.entryOf u c i b = some k) : k < c := by
  unfold Batch.entryOf at h
  dsimp only at h
  split at h
  · obtain rfl := Option.some.inj h; omega
  · cases h
theorem entry_lane {c o k i : ℕ} (h : k < c / o) (ho : 0 < o) : k * o + i % o < c := by
  have := Nat.mod_lt i ho
  have := Nat.div_mul_le_self c o
  nlinarith
theorem rows_lt {d : Dot} {i : ℕ} (h : DotOk d) (hi : i < d.rows.val * d.cols.val * d.outer.val) : i / d.outer.val / d.cols.val < d.rows.val := by
  rw [Nat.div_lt_iff_lt_mul h.sizes.2.2.1.1, Nat.div_lt_iff_lt_mul h.sizes.1.1]; exact hi

theorem dot_reads_spec (W : Words64) {P : Plan} (hP : Framed P) {ring} (d : Dot) (h : DotOk d) (hl : SideOk P ring d d.left) (hr : SideOk P ring d d.right)
    (i : Usize) (hi : i.val < d.rows.val * d.cols.val * d.outer.val) (o : alloc.vec.Vec (Wire × Usize)) (ho : o.val.length < 2 ^ 40) :
    rows.dot_reads P d i o ⦃ r => laneList r = laneList o ++ ((List.range d.inner.val).filterMap (dotPair P d i.val)).flatMap both2 ⦄ := by
  have big := umax W
  obtain ⟨⟨o1, o2⟩, ⟨r1, r2⟩, ⟨c1, c2⟩, n1, n2⟩ := h.sizes
  have lt := rows_lt h hi
  have cl := (hP.nodes _ hl.1).2.2.1
  have cr := (hP.nodes _ hr.1).2.2.1
  rw [cap_eq] at cl cr
  unfold rows.dot_reads
  step as ⟨e, he⟩
  step as ⟨m, hm⟩
  step with count_spec P _ hl.1 as ⟨a, ha⟩
  step as ⟨a', ha'⟩
  step with count_spec P _ hr.1 as ⟨c, hc⟩
  step as ⟨c', hc'⟩
  refine index_loop _ (fun k s => laneList s = laneList o ++ ((List.range k).filterMap (dotPair P d i.val)).flatMap both2) _ _ _ o (by simp)
    (by simp) ?_ ?_
  · intro k it it' s hk eq hs
    have len : s.val.length ≤ o.val.length + 2 * k.val := by
      have := congrArg List.length hs
      rw [List.length_append, both_length] at this
      have h2 := List.length_filterMap_le (dotPair P d i.val) (List.range k.val)
      simp at this h2; omega
    have : a'.val ≤ a.val := ha' ▸ Nat.div_le_self ..
    have : c'.val ≤ c.val := hc' ▸ Nat.div_le_self ..
    have := Nat.mod_lt e.val c1
    simp only [rows.dot_reads_loop.body, eq, bind_tc_ok]
    step as ⟨x1, h1⟩
    step as ⟨x2, h2⟩
    refine spec_bind ((Dots.entries_holds W).1 d.left x1 k x2 h.left (by rw [h1, he]; omega) (by omega) (by simp [h2, ha] at *; omega)) fun y hy => ?_
    step as ⟨x3, h3⟩
    step as ⟨x4, h4⟩
    refine spec_bind ((Dots.entries_holds W).1 d.right x3 k x4 h.right (by omega) (by omega) (by simp [h4, hc] at *; omega)) fun z hz => ?_
    have e2 : x2.val = (node P d.left.wire.val).count.val / d.outer.val := by simp [h2, ha', ha]
    have e4 : x4.val = (node P d.right.wire.val).count.val / d.outer.val := by simp [h4, hc', hc]
    rw [h1, he, e2] at hy
    rw [h3, he, e4] at hz
    rw [List.range_succ, List.filterMap_append, List.flatMap_append, ← List.append_assoc, ← hs]
    have pr : dotPair P d i.val k.val = y.bind fun y => z.map fun z => ((d.left.wire.val, y.val * d.outer.val + m.val), d.right.wire.val,
        z.val * d.outer.val + m.val) := by
      simp only [dotPair, ← hy, ← hz, hm]
      cases y <;> cases z <;> rfl
    rcases y with _ | y
    · exact (spec_ok _).2 ⟨_, rfl, by simp [pr]⟩
    rcases z with _ | z
    · exact (spec_ok _).2 ⟨_, rfl, by simp [pr]⟩
    have := entry_lane (i := i.val) (entryOf_lt hy.symm) o1
    have := entry_lane (i := i.val) (entryOf_lt hz.symm) o1
    dsimp only
    step as ⟨u1, g1⟩
    step as ⟨u2, g2⟩
    step as ⟨s1, g3⟩
    have : s1.val.length = s.val.length + 1 := by simp [g3]
    step as ⟨u3, g4⟩
    step as ⟨u4, g5⟩
    step as ⟨s2, g6⟩
    refine ⟨_, rfl, ?_⟩
    simp [laneList, g6, g3, pr, g2, g1, g5, g4]
  · intro it it' s e h
    simp only [rows.dot_reads_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

theorem across_spec (W : Words64) (r : rows.Reads) (w : Wire) (i s n : Usize) (h : i.val + n.val < 2 ^ 40) (hs : s.val + n.val < 2 ^ 40)
    (h1 : r.lanes.val.length < 2 ^ 40) (h2 : r.linear.val.length < 2 ^ 40) : rows.Reads.across r w i s n ⦃ x => x.pairs = r.pairs ∧
      laneList x.lanes = laneList r.lanes ++ (List.range n.val).map (fun k => (w.val, i.val + k)) ∧
      signsOf x.linear = signsOf r.linear ++ (List.range n.val).map fun k => (false, s.val + k) ⦄ := by
  have big := umax W
  refine index_loop _ (fun k x => x.pairs = r.pairs ∧ laneList x.lanes = laneList r.lanes ++ (List.range k).map (fun k => (w.val, i.val + k)) ∧
    signsOf x.linear = signsOf r.linear ++ (List.range k).map fun k => (false, s.val + k)) _ _ _ r (by simp) (by simp) ?_ ?_
  · rintro k it it' x hk e ⟨g1, g2, g3⟩
    have l2 := congrArg List.length g2
    have l3 := congrArg List.length g3
    simp only [List.length_append, List.length_map, List.length_range] at l2 l3
    simp only [rows.Reads.across_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨v, hv⟩
    step as ⟨c, hc⟩
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, g1, ?_, ?_⟩
    · rw [List.range_succ, List.map_append, ← List.append_assoc, ← g2]; simp [laneList, hv, ha]
    · rw [List.range_succ, List.map_append, ← List.append_assoc, ← g3]; simp [signsOf, hv', hc]
  · intro it it' s e h
    simp only [rows.Reads.across_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

theorem parts_loop (W : Words64) (P : Plan) (l : alloc.vec.Vec Wire) (i n : Usize) (hn : n.val = l.val.length) (hl : l.val.length < cap)
    (hw : ∀ a ∈ l.val, a.val < P.nodes.val.length) (r : rows.Reads) (h1 : r.lanes.val.length < 2 ^ 40) (h2 : r.linear.val.length < 2 ^ 40) :
    rows.reads_loop1 ⟨0#usize, n⟩ P l i r ⦃ x => x.pairs = r.pairs ∧ laneList x.lanes = laneList r.lanes ++ l.val.map (fun a => (a.val, i.val)) ∧
      signsOf x.linear = signsOf r.linear ++ l.val.map fun a => (false, (node P a.val).slot.val) ⦄ := by
  have big := umax W
  rw [cap_eq] at hl
  refine Batch.Proof.list_loop l.val _ (fun m x => x.pairs = r.pairs ∧ laneList x.lanes = laneList r.lanes ++ m.map (fun a => (a.val, i.val)) ∧
    signsOf x.linear = signsOf r.linear ++ m.map fun a => (false, (node P a.val).slot.val)) _ n r hn (by simp) ?_ ?_
  · rintro k it it' x hk e ⟨g1, g2, g3⟩ -
    have l2 := congrArg List.length g2
    have l3 := congrArg List.length g3
    simp only [List.length_append, List.length_map, List.length_take] at l2 l3
    simp only [rows.reads_loop1.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨v, hv⟩
    step as ⟨c, hc⟩
    refine spec_bind (node_at c (hc ▸ hw _ (List.getElem_mem hk))) fun y hy => ?_
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, g1, ?_, ?_⟩
    · rw [List.map_append, ← List.append_assoc, ← g2]; simp [laneList, hv, ha]
    · rw [List.map_append, ← List.append_assoc, ← g3]; simp [signsOf, hv', hc, hy]
  · intro it it' s e h
    simp only [rows.reads_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

theorem linear_eq (P : Plan) (L : Line) (i : ℕ) : (linear P L i).map (·.1) = L.form.linear.toList.flatMap (fun a =>
      (List.range (if L.slot = none then (node P a.val).count.val else 1)).map fun k => (a.val, i + k)) ++ L.parts.val.map (fun a => (a.val, i)) ++
      L.wire.toList.map (fun a => (a.val, i)) ∧ (linear P L i).map (·.2) = L.form.linear.toList.flatMap (fun a =>
      (List.range (if L.slot = none then (node P a.val).count.val else 1)).map fun k => (false, L.slot.elim 0 (·.val) + k)) ++
      L.parts.val.map (fun a => (false, (node P a.val).slot.val)) ++ L.wire.toList.map fun _ => (true, L.slot.elim 0 (·.val)) := by
  simp [linear, List.map_flatMap, Function.comp_def]
/-- The sizes of a line. -/
theorem line_sizes {P : Plan} (hP : Framed P) {L : Line} (h : Slots.LineOk P L) : L.form.products.val.length < cap ∧
    (∀ p ∈ L.form.products.val, IsWire P p.1.val L.ring L.count.val ∧ IsWire P p.2.val L.ring L.count.val) ∧ L.slot.elim 0 (·.val) < P.terms.slots.val ∧
    (∀ a ∈ L.form.linear, IsWire P a.val L.ring (if L.slot = none then P.terms.slots.val else L.count.val)) ∧
    (∀ a ∈ L.wire, IsWire P a.val L.ring L.count.val) ∧ (∀ a ∈ L.public, Slots.Replied P a.val L.ring L.count.val) ∧ (L.slot = none → L.count.val = 1) := by
  obtain ⟨-, -, -, h⟩ := h
  cases e : L.slot with
  | some s =>
    rw [e] at h
    obtain ⟨a, ⟨-, b, c⟩, -, d, f⟩ := h
    exact ⟨b, fun p m => ⟨c _ (formWires_mem m).1, c _ (formWires_mem m).2⟩, a, fun w m => c _ (by simp [formWires, Option.mem_def.1 m]), d, f, nofun⟩
  | none =>
    rw [e] at h
    obtain ⟨a, b, -, c, d, w, m, f⟩ := h
    have := hP.slots_bounds
    refine ⟨by simp [b, cap], by simp [b], this.1, fun w' m' => ?_, by simp [c], by simp [d], fun _ => a⟩
    obtain rfl := Option.mem_unique m m'
    simpa using f
theorem pairs_le {P : Plan} (hP : Framed P) {L : Line} (h : Slots.LineOk P L) (i : ℕ) : (pairs P L i).length < 2 ^ 33 := by
  have := (line_sizes hP h).1
  rw [cap_eq] at this
  rw [pairs_eq, List.length_append, List.length_map]
  cases e : L.dot with
  | none => simp; omega
  | some d =>
    have h2 := List.length_filterMap_le (dotPair P d i) (List.range d.inner.val)
    have := (h.2.1 d e).1.2.1.sizes.2.2.2.2
    simp at h2 ⊢; omega
theorem parts_lt {P : Plan} {L : Line} (h : Slots.LineOk P L) : L.parts.val.length < 32 := by
  cases e : L.parts.val with
  | nil => simp
  | cons a l => rw [← e]; exact (h.2.2.1 a (by simp [e])).2.2
theorem linear_le {P : Plan} (hP : Framed P) {L : Line} (h : Slots.LineOk P L) (i : ℕ) : (linear P L i).length < 64 := by
  have s := (line_sizes hP h).2.2.2.1
  have := hP.slots_bounds
  have hp := parts_lt h
  rw [← List.length_map (·.1), (linear_eq P L i).1]
  simp only [List.length_append, List.length_map]
  have : L.wire.toList.length ≤ 1 := by cases L.wire <;> simp
  cases e : L.form.linear with
  | none => simp; omega
  | some a =>
    have g := (s a e).2.2
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map, List.length_range]
    split
    · next k => rw [if_pos k] at g; omega
    · omega
/-- The lanes that a row reads lie on wires of its ring. -/
theorem reads_mem {P : Plan} (hP : Framed P) {L : Line} (h : Slots.LineOk P L) {i : ℕ} (hi : i < L.count.val) :
    ∀ a ∈ reads P L i, a.1 < P.nodes.val.length ∧ (node P a.1).ring = L.ring ∧ a.2 < (node P a.1).count.val := by
  obtain ⟨-, s2, -, s4, s5, -, s7⟩ := line_sizes hP h
  have wire {w c j} (h : IsWire P w L.ring c) (hj : j < c) : w < P.nodes.val.length ∧ (node P w).ring = L.ring ∧ j < (node P w).count.val :=
    ⟨h.1, h.2.1, h.2.2 ▸ hj⟩
  intro a ha
  rw [reads, (linear_eq P L i).1, pairs_eq] at ha
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, Option.mem_toList, List.mem_filterMap, List.mem_range] at ha
  rcases ha with ⟨p, ⟨q, hq, rfl⟩ | ⟨d, hd, b, -, e⟩, ha⟩ | (⟨w, hw, k, hk, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
  · rcases List.mem_pair.1 ha with rfl | rfl
    exacts [wire (s2 q hq).1 hi, wire (s2 q hq).2 hi]
  · obtain ⟨⟨-, ok, -, -, l⟩, r, -⟩ := h.2.1 d hd
    simp only [dotPair, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩ := e
    rcases List.mem_pair.1 ha with rfl | rfl
    exacts [⟨l.1, l.2.1, entry_lane (entryOf_lt hy) ok.sizes.1.1⟩, ⟨r.1, r.2.1, entry_lane (entryOf_lt hz) ok.sizes.1.1⟩]
  · have g := s4 w hw
    refine ⟨g.1, g.2.1, ?_⟩
    split at hk
    · next e => have := s7 e; dsimp only; omega
    · next e => rw [if_neg e] at g; rw [g.2.2]; dsimp only; omega
  · exact wire (h.2.2.1 w hw).1 hi
  · exact wire (s5 w hw) hi

theorem reads_on (W : Words64) {P : Plan} (hP : Framed P) {L : Line} (h : Slots.LineOk P L) (i : Usize)
    (hi : i.val < L.count.val) : rows.reads P L i ⦃ r => IsReads P L i.val r ⦄ := by
  have big := umax W
  obtain ⟨s1, -, s3, s4, -, -, s7⟩ := line_sizes hP h
  have pl := pairs_le hP h i.val
  have hp : L.parts.val.length < cap := (parts_lt h).trans (by simp [cap])
  have sb := hP.slots_bounds
  obtain ⟨e1, e2⟩ := linear_eq P L i.val
  unfold rows.reads
  simp only [lift, bind_tc_ok]
  generalize es : core.option.Option.unwrap_or L.slot 0#usize = s
  have es : s.val = L.slot.elim 0 (·.val) := by rw [← es]; cases L.slot <;> rfl
  refine spec_bind (products_loop W _ i _ (by simp) s1 _ rfl) fun l1 h1 => ?_
  refine spec_bind (Pₘ := fun l2 => laneList l2 = (pairs P L i.val).flatMap both2) ?_ fun l2 h2 => ?_
  · rw [pairs_eq, List.flatMap_append, ← h1]
    cases e : L.dot with
    | none => simp
    | some d =>
      obtain ⟨⟨-, ok, -, -, l⟩, r, c, -⟩ := h.2.1 d e
      have := congrArg List.length h1
      rw [both_length, cap_eq] at *
      exact spec_mono (dot_reads_spec W hP d ok l r i (c ▸ hi) l1 (by simp at this; omega)) fun _ e => by simpa using e
  have n2 : l2.val.length = 2 * (pairs P L i.val).length := by rw [← both_length, ← h2, List.length_map]
  step as ⟨n, hn⟩
  have hn : n.val = (pairs P L i.val).length := by simp at hn; omega
  refine spec_bind (Pₘ := fun x => x.pairs = n ∧ laneList x.lanes = laneList l2 ++ L.form.linear.toList.flatMap (fun a =>
      (List.range (if L.slot = none then (node P a.val).count.val else 1)).map fun k => (a.val, i.val + k)) ∧
      signsOf x.linear = L.form.linear.toList.flatMap (fun a =>
      (List.range (if L.slot = none then (node P a.val).count.val else 1)).map fun k => (false, s.val + k)) ∧
      x.lanes.val.length < 2 ^ 35 ∧ x.linear.val.length ≤ 16) ?_ ?_
  · cases e : L.form.linear with
    | none => simp [signsOf]; omega
    | some w =>
      have g := s4 w e
      have hc : L.count.val < 2 ^ 34 := by
        by_cases k : L.slot = none
        · rw [s7 k]; norm_num
        · have := (hP.nodes _ g.1).2.2.1
          rw [g.2.2, if_neg k, cap_eq] at this; omega
      have fin (c : Usize) (hc : c.val = if L.slot = none then (node P w.val).count.val else 1) (hc' : c.val ≤ 16) :
          rows.Reads.across ⟨l2, n, alloc.vec.Vec.new _⟩ w i s c ⦃ x => x.pairs = n ∧ laneList x.lanes = laneList l2 ++ (some w).toList.flatMap (fun a =>
            (List.range (if L.slot = none then (node P a.val).count.val else 1)).map fun k => (a.val, i.val + k)) ∧
            signsOf x.linear = (some w).toList.flatMap (fun a =>
            (List.range (if L.slot = none then (node P a.val).count.val else 1)).map fun k => (false, s.val + k)) ∧
            x.lanes.val.length < 2 ^ 35 ∧ x.linear.val.length ≤ 16 ⦄ := by
        refine spec_mono (across_spec W _ w i s c (by omega) (by omega) (by dsimp only; omega) (by simp)) fun x ⟨a1, a2, a3⟩ => ?_
        have b2 := congrArg List.length a2
        have b3 := congrArg List.length a3
        simp at b2 b3
        exact ⟨a1, by simpa [hc] using a2, by simpa [hc, signsOf] using a3, by omega, by omega⟩
      dsimp only
      by_cases k : L.slot = none
      · simp only [show L.slot.isNone = true by simp [k], ↓reduceIte]
        rw [if_pos k] at g
        step with count_spec P _ g.1 as ⟨c, hc⟩
        exact fin c (by rw [if_pos k, hc]) (by rw [hc, g.2.2]; omega)
      · simp only [show L.slot.isNone = false by simpa [Option.isSome_iff_ne_none] using k, Bool.false_eq_true, ↓reduceIte]
        exact fin _ (by rw [if_neg k]; rfl) (by simp)
  rintro x ⟨x1, x2, x3, x4, x5⟩
  refine spec_bind (parts_loop W P _ i _ (by simp) hp (fun a m => (h.2.2.1 a m).1.1) x (by omega) (by omega)) fun y ⟨y1, y2, y3⟩ => ?_
  have b2 := congrArg List.length y2
  have b3 := congrArg List.length y3
  simp only [List.length_append, List.length_map] at b2 b3
  rw [cap_eq] at hp
  rw [x2, h2] at y2
  rw [x3] at y3
  unfold IsReads
  rw [reads, e1, e2, ← es]
  cases e : L.wire with
  | none => exact (spec_ok _).2 ⟨by simpa using y2, by rw [y1, x1, hn], by simpa using y3⟩
  | some w =>
    dsimp only
    step as ⟨a, ha⟩
    step as ⟨c, hc⟩
    refine ⟨?_, by rw [y1, x1, hn], ?_⟩
    · rw [ha, List.map_append]; exact (congrArg (· ++ _) y2).trans (by simp)
    · rw [hc, List.map_append]; exact (congrArg (· ++ _) y3).trans (by simp)

theorem reads_spec (W : Words64) {len} (h : Facts b len) {k : ℕ} (hk : k < b.P.lines.val.length) (i : Usize) (hi : i.val < (line b.P k).count.val) :
    rows.reads b.P (line b.P k) i ⦃ r => IsReads b.P (line b.P k) i.val r ∧ (reads b.P (line b.P k) i.val).length < 2 ^ 40 ∧
      ∀ a ∈ reads b.P (line b.P k) i.val, a.1 < b.P.nodes.val.length ∧ (node b.P a.1).ring = (line b.P k).ring ∧ a.2 < (node b.P a.1).count.val ⦄ := by
  have hP := h.plan.1.toFramed
  have ok := (h.lines k hk).1
  refine spec_mono (reads_on W hP ok i hi) fun r hr => ⟨hr, ?_, reads_mem hP ok hi⟩
  have := pairs_le hP ok i.val
  have := linear_le hP ok i.val
  rw [reads, List.length_append, both_length, List.length_map]; omega

end Refine.SeedEngineFirm.Dispute
