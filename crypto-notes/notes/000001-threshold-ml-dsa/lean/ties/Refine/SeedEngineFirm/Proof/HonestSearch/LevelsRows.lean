import Refine.SeedEngineFirm.Proof.HonestSearch.Base
import Refine.SeedEngineFirm.Proof.Dispute.Rows
import Refine.SeedEngineFirm.Proof.Honest.Track.Levels
/-! # The first claims of a true preparer weigh its rows -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open seed_engine.firm.dispute
open Common (Bytes)
open Honest.Track (Sited)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len : ℕ} {o : Own R} {log : ℕ → ℕ → Bytes} {W : Walk R}

theorem range_sum (f : ℕ → R) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n <;> simp [List.range_succ, sum_range_succ, *]
theorem flat_sum {α β : Type} (l : List α) (f : α → List β) (g : β → R) : ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l <;> simp [*]
theorem sited_of {P : Plan} (h : Known P C) (hP : Valid P.terms) : ∃ pt slot, Sited C.toField pt slot P := by
  cases h
  exacts [⟨_, _, Honest.Track.sitedK hP⟩, ⟨_, _, Honest.Track.sitedF hP⟩, ⟨_, _, Honest.Track.sitedP hP⟩, ⟨_, _, Honest.Track.sitedL hP (by omega)⟩]
/-- The small and the whole lines, and the first claim of slot s. -/
abbrev smallLines (C : Dead R T) (v : View R) := Slots.smalls C.toField v.P v.t v.w
abbrev wholeLines (C : Dead R T) (v : View R) := Slots.wholes C.toField v.P v.t v.w
abbrev slotClaim (C : Dead R T) (v : View R) (s : ℕ) : Check.Parts R := Slots.claim C.toField v.P v.t v.x v.w false s v.x.points
theorem lines_split : lines C v = (smallLines C v).map (fun a => (C.on a.1, a)) ++ (wholeLines C v).map fun a => (C.toChecks, a) := by
  rw [lines, Slots.order_length, List.range_add, List.map_append, smallLines, wholeLines, Slots.smalls, Slots.wholes, List.range'_eq_map_range]
  simp only [List.map_map]
  congr 1 <;> refine List.map_congr_left fun k hk => ?_ <;> have := List.mem_range.1 hk
  · simp only [Function.comp, Slots.ringAt, if_pos this]; rfl
  · simp only [Function.comp, Slots.ringAt, if_neg (show ¬ v.t.small.val.length + k < v.t.small.val.length by omega)]
variable (h : Honestly C I v len o log)
include h
theorem Honestly.ht : Slots.TestOk C.toField v.P v.t := h.test.test.2.1
theorem Honestly.framed : Framed v.P := h.facts.plan.1.toFramed
theorem Honestly.sited : ∃ pt slot, Sited C.toField pt slot v.P := sited_of h.laws.known h.framed.terms
theorem Honestly.lanes_len {w c ring} (hw : IsWire v.P w ring c) (r : C.narrow ring) (t : (v.x.points w).There) : (C.lanes (v.x.points w)).length = c := by
  obtain ⟨d, hd⟩ := h.faithful.points.2.2.1 w hw.1
  rw [hw.2.1, hw.2.2] at hd
  exact lanes_length h.laws.known h.framed.degree r hd t
/-- What a small line of the test gives. -/
theorem Honestly.small_line {a} (m : a ∈ smallLines C v) : a.1 ∈ (Slots.order v.t).map (line v.P) ∧ C.narrow a.1.ring ∧ Slots.LineOk v.P a.1 ∧
    a.1.form.star = none ∧ (∃ s, a.1.slot = some s ∧ FormOk v.P a.1.form a.1.ring a.1.count.val) ∧
    (∀ w ∈ formWires a.1.form ++ nats a.1.parts.val ++ nats a.1.wire.toList, (v.x.points w).There) ∧
    ∀ d ∈ a.1.dot, ∀ u ∈ [d.left, d.right], (v.x.points u.wire.val).There ∧
      (C.lanes (v.x.points u.wire.val)).length = (node v.P u.wire.val).count.val := by
  obtain ⟨_, _, S⟩ := h.sited
  obtain ⟨i, mi, e, m', -, ok, s, es, -⟩ := Honest.Track.small_facts S h.ht m
  obtain ⟨lt, r, -⟩ := h.ht.small i mi
  obtain ⟨t1, t2, -, -, t5⟩ := h.faithful.there.1.2 i m'
  have st := (h.facts.lines i lt).2.2.1
  have k := ok.2.2.2
  rw [es] at k
  rw [← e] at r t1 t2 t5 st
  refine ⟨List.mem_map.2 ⟨i, m', e.symm⟩, r, ok, st, ⟨s, es, k.2.1⟩, fun w mw => ?_, fun d ed u mu => ?_⟩
  · rcases List.mem_append.1 mw with mw | mw
    · exact t1 w (by simpa [Batch.reads, starWires, st] using mw)
    · obtain ⟨b, mb, rfl⟩ := List.mem_map.1 mw; exact t2 b (by simpa using mb)
  · obtain ⟨⟨-, -, -, -, l⟩, l', -⟩ := ok.2.1 d ed
    rcases List.mem_pair.1 mu with rfl | rfl
    · exact ⟨(t5 d ed).1, h.lanes_len ⟨l.1, rfl, rfl⟩ (l.2.1 ▸ r) (t5 d ed).1⟩
    · exact ⟨(t5 d ed).2, h.lanes_len ⟨l'.1, rfl, rfl⟩ (l'.2.1 ▸ r) (t5 d ed).2⟩
theorem Honestly.pair_len {a} (m : a ∈ smallLines C v) {p} (hp : p ∈ a.1.form.products.val) :
    (C.lanes (v.x.points p.1.val)).length = a.1.count.val ∧ (C.lanes (v.x.points p.2.val)).length = a.1.count.val := by
  obtain ⟨-, r, -, -, ⟨s, -, f⟩, t, -⟩ := h.small_line m
  have k := Slots.pair_mem hp
  exact ⟨h.lanes_len (f.2.2 _ k.1) r (t _ (by simp [k.1])), h.lanes_len (f.2.2 _ k.2) r (t _ (by simp [k.2]))⟩
theorem small_full {l} (m : l ∈ smallLines C v) : (if v.t.blocks.val = [] then 0 else dot (lefts (C.on l.1) v.x.points l) (rights (C.on l.1) v.x.points l)) +
      dot (dotLefts C.toChecks v.x.points l) (dotRights C.toChecks v.x.points l) +
      (Slots.ownRows C.toField v.t v.x false l + dotPlain (C.on l.1) v.x l) = Honest.Track.full C.toField v.x l := by
  obtain ⟨-, r, ok, st, -⟩ := h.small_line m
  unfold Honest.Track.full Slots.ownRows dotPlain dotLefts dotRights Slots.InRows
  cases c : l.1.dot with
  | some d =>
    obtain ⟨-, -, -, k1, -⟩ := ok.2.1 d c
    simp only [lefts, k1, Option.toList_some, List.flatMap_singleton, Option.elim_some, over_add]
    rw [Dots.joins R C.basis d C.pack l.2 fun a => C.lanes (v.x.points a)]
    simp only [List.flatMap_nil, dot, List.zipWith_nil_left, List.sum_nil, ite_self, zero_add, reduceCtorEq, if_false]
    rfl
  | none =>
    by_cases h0 : v.t.blocks.val = []
    · simp [h0, dot]
    have k := dot_small (C := C.on l.1) (x := v.x) (l := l) h.laws.pack.2.1 rfl fun p hp => (h.pair_len m hp).1.le
    rw [if_neg h0, eq_sub_of_add_eq k]
    simp only [rowSum, h0, false_and, if_false, if_true, Option.toList_none, List.flatMap_nil, dot, List.zipWith_nil_left, List.sum_nil,
      Option.elim_none, add_zero, ← sum_add_distrib, ← sum_sub_distrib, Bool.false_eq_true]
    exact sum_congr rfl fun i _ => by simp only [Check.row, productsAt, Field.on, st, Option.elim_none]; ring
theorem Honestly.starless (s : ℕ) (l : List (Line × List R)) (hl : ∀ a ∈ l, a ∈ smallLines C v) :
    l.flatMap (Slots.starLefts C.toField v.x.points) = [] ∧ l.flatMap (starRights C.toChecks v.x.points) = [] := by
  constructor <;> refine List.flatMap_eq_nil_iff.2 fun a m => ?_ <;> simp [Slots.starLefts, starRights, (h.small_line (hl a m)).2.2.2.1]
/-- The two parts of X and of Y in the first claim. -/
theorem first_whole (s : ℕ) : let here := (smallLines C v).filter (inSlot s); let all := (wholeLines C v).filter (inSlot s)
    (slotClaim C v s).xw = all.flatMap (lefts C.toChecks v.x.points) ++ (here.flatMap (dotLefts C.toChecks v.x.points) ++
      (Slots.lastsIn v.t s).map fun a => Slots.head C.toField v.x a.mask) ∧
    (slotClaim C v s).yw = all.flatMap (rights C.toChecks v.x.points) ++ (here.flatMap (dotRights C.toChecks v.x.points) ++
      (Slots.lastsIn v.t s).map fun _ => 0) := by
  have := h.starless s (if v.t.blocks.val = [] ∧ ¬ false = true then [] else (smallLines C v).filter (inSlot s)) fun a m => by
    split at m
    · cases m
    · exact (List.mem_filter.1 m).1
  simp only [Slots.claim, this.1, this.2, List.nil_append, and_self]
/-- The weighted rows of a line in slot s. -/
def weighedRows (C : Dead R T) (v : View R) (s : ℕ) (l : Checks R × Line × List R) : R :=
  ∑ i ∈ range l.2.1.count.val, factor C l i * rowAt C v.P v.x l.2.1 i s
theorem small_rows {a} (m : a ∈ smallLines C v) (s : ℕ) : weighedRows C v s (C.on a.1, a) =
    partsIn (C.on a.1) v.P v.x s a + if inSlot s a then Honest.Track.full C.toField v.x a else 0 := by
  obtain ⟨-, r, ok, st, ⟨b, eb, -⟩, -, td⟩ := h.small_line m
  have nw := (h.laws.narrow _ r).1
  have row : ∀ i < a.1.count.val, rowAt C v.P v.x a.1 i s = (a.1.parts.val.map fun p =>
      if (node v.P p.val).slot.val = s then (C.lanes (v.x.points p.val)).getD i 0 else 0).sum + if inSlot s a then ownBy C.lanes v.x a.1 i else 0 := by
    intro i hi
    have pairs : ((pairs v.P a.1 i).map fun p => (C.lanes (v.x.points p.1.1)).getD p.1.2 0 * (C.lanes (v.x.points p.2.1)).getD p.2.2 0).sum =
        (a.1.form.products.val.map fun p => (C.lanes (v.x.points p.1.val)).getD i 0 * (C.lanes (v.x.points p.2.val)).getD i 0).sum +
        a.1.dot.elim 0 fun d => (dotLanes d (C.lanes (v.x.points d.left.wire.val)) (C.lanes (v.x.points d.right.wire.val))).getD i 0 := by
      rw [pairs_eq, List.map_append, List.sum_append, List.map_map]
      refine congrArg₂ _ rfl ?_
      cases e : a.1.dot with
      | none => rfl
      | some d => simpa using dot_pairs (fun w => C.lanes (v.x.points w)) d ((ok.2.1 d e).2.2.1 ▸ hi) (td d e _ (by simp)).2 (td d e _ (by simp)).2
    rw [rowAt, partOf_reads]
    simp only [Dead.lane, if_neg nw, pairs, linear, eb, List.map_append, List.sum_append, List.map_map, Function.comp_def, ownBy, inSlot,
      beq_iff_eq, reduceCtorEq, if_false, Option.elim_some]
    cases a.1.form.linear <;> cases a.1.wire <;> cases a.1.public <;> by_cases c : b.val = s <;> simp [c] <;> ring
  rw [weighedRows, sum_congr rfl fun i hi => by rw [row i (mem_range.1 hi), mul_add], sum_add_distrib]
  unfold Honest.Track.full
  cases e : a.1.dot with
  | none =>
    congr 1
    · rw [← sum_swap, partsIn]
      refine congrArg _ (List.map_congr_left fun p _ => ?_)
      split
      · exact sum_congr rfl fun i _ => by simp only [factor, e, Option.elim_none, entry, Field.on, if_true]
      · simp
    · split
      · exact sum_congr rfl fun i _ => by rw [row_own e st]; simp only [factor, e, Option.elim_none]
      · simp
  | some d =>
    obtain ⟨fit, -, c, p, -, q, -⟩ := ok.2.1 d e
    rw [partsIn, q]
    simp only [List.map_nil, List.sum_nil, mul_zero, sum_const_zero, Option.elim_some]
    split
    · rw [over_eq (C.on a.1) e fit.2.1, ← c]
      exact congrArg _ (sum_congr rfl fun i _ => by rw [← dot_own e p, add_comm]; rfl)
    · simp
theorem whole_rows {a} (m : a ∈ wholeLines C v) {s : ℕ} (hs : s < v.P.terms.slots.val) : weighedRows C v s (C.toChecks, a) = match a.1.slot with
    | some b => if b.val = s then ∑ i ∈ range a.1.count.val, rowWeight C.toChecks a i * row C.toChecks v.x a.1 i else 0
    | none => rowWeight C.toChecks a 0 * row C.toChecks v.x a.1 s := by
  obtain ⟨_, _, S⟩ := h.sited
  obtain ⟨i, -, -, -, r, ok, d, p, st⟩ := Honest.Track.whole_facts S h.ht m
  have wh : IsWhole a.1.ring := r ▸ h.laws.shape.2.2.2.2.2.2.2.1
  have ns : a.1.ring ≠ C.small := r ▸ S.ne.symm
  have k := ok.2.2.2
  simp only [weighedRows, rowAt, partOf_reads, factor, d, Option.elim_none, pairs, linear, p, Dead.lane, if_pos wh, row, plain, entry, if_neg ns, st,
    Option.toList_none, List.flatMap_nil, List.append_nil, List.map_nil, List.map_append, List.sum_append, List.map_map, Function.comp_def]
  cases e : a.1.slot with
  | some b =>
    simp only [Option.elim_some, reduceCtorEq, if_false]
    split
    · next c => exact sum_congr rfl fun i _ => by cases a.1.form.linear <;> cases a.1.wire <;> simp [c] <;> ring
    · next c => exact sum_eq_zero fun i _ => by cases a.1.form.linear <;> cases a.1.wire <;> simp [c]
  | none =>
    rw [e] at k
    obtain ⟨k1, k2, -, k4, k5, w, ew, hw⟩ := k
    simp only [k1, k2, k4, k5, Option.mem_def.1 ew, hw.2.2, sum_range_one, Option.elim_none, Option.elim_some, if_true, List.map_nil, List.sum_nil,
      ite_self, Option.toList_some, Option.toList_none, List.flatMap_singleton, List.map_map, Function.comp_def, zero_add, add_zero, sub_zero,
      Bool.false_eq_true, if_false, one_mul]
    rw [range_sum, sum_ite_eq' , if_pos (mem_range.2 hs)]
/-- The error of the first claim of a slot is the weighted sum of all rows in it. -/
theorem first_error {s : ℕ} (hs : s < v.P.terms.slots.val) : (slotClaim C v s).error C.toChecks = ((lines C v).map (weighedRows C v s)).sum := by
  obtain ⟨_, _, S⟩ := h.sited
  have dl : ∀ l : Line × List R, (dotLefts C.toChecks v.x.points l).length = (dotRights C.toChecks v.x.points l).length := fun l => by
    simp only [dot_lengths]
  have ll : ∀ (D : Checks R) l, (lefts D v.x.points l).length = (rights D v.x.points l).length := fun D l => by rw [lefts_length, rights_length]
  rw [lines_split, List.map_append, List.sum_append, List.map_map, List.map_map, error_eq _ (Honest.Track.pack_dvd ..), (first_whole h s).1,
    (first_whole h s).2, List.map_congr_left (l := wholeLines C v) (f := weighedRows C v s ∘ fun a => (C.toChecks, a)) fun l hl =>
      (whole_rows h hl hs).trans (Honest.Track.whole_sum (v := v.x) (s := s) S h.ht hl).symm,
    List.map_congr_left (l := smallLines C v) (f := weighedRows C v s ∘ fun a => (C.on a.1, a)) (g := fun l => (if inSlot s l then if v.t.blocks.val = [] then 0 else
      dot (lefts (C.on l.1) v.x.points l) (rights (C.on l.1) v.x.points l) else 0) + (if inSlot s l then
      dot (dotLefts C.toChecks v.x.points l) (dotRights C.toChecks v.x.points l) else 0) + Slots.smallAt C.toField v.P v.t v.x false s l) fun l hl => by
      obtain ⟨-, -, -, -, ⟨a, ea, -⟩, -⟩ := h.small_line hl
      rw [Function.comp, small_rows h hl, Slots.small_at _ _ _ (show l.1.slot ≠ none by simp [ea]), ← small_full h hl]
      split <;> ring]
  simp only [Slots.claim, List.sum_append, List.sum_map_add, ← sum_filter']
  rw [dot_append (by simp only [List.length_flatMap, ll]), dot_append (by simp only [List.length_flatMap, dl]), Honest.Track.dot_zeros,
    dot_flatMap _ _ _ fun l => ll _ l, dot_flatMap _ _ _ (ll _), dot_flatMap _ _ _ dl]
  by_cases h0 : v.t.blocks.val = [] <;> simp [h0] <;> ring
omit h in
theorem rows_sum (s : ℕ) : ((rows v).map (weighedAt C v s)).sum = ((lines C v).map (weighedRows C v s)).sum := by
  rw [rows, flat_sum, lines, List.map_map]
  refine congrArg _ (List.ext_getElem (by simp) fun k h1 h2 => ?_)
  have hk : k < (Slots.order v.t).length := by simpa using h2
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, List.map_map, Function.comp_def, weighedAt, zero_add, lines_at hk,
    Option.elim_some, weighedRows, Slots.weighed, getElem!_pos (Slots.order v.t) k hk, range_sum]
/-- The term on all rows weighs the errors of the first claims. -/
theorem rows_true : term C v o (0, (rows v).length) =
    ∑ s ∈ range v.P.terms.slots.val, (factors C v o).getD s 0 * (slotClaim C v s).error C.toChecks := by
  have l : (factors C v o).length = v.P.terms.slots.val := by simp [factors]
  rw [show term C v o _ = termBy C v (factors C v o) _ from rfl, termBy_eq, l, range'_all]
  exact sum_congr rfl fun s hs => by rw [rows_sum, first_error h (mem_range.1 hs)]

end Refine.SeedEngineFirm.Dispute
