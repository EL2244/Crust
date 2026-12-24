import Refine.SeedEngineFirm.Proof.SearchEnds.Descent
import Refine.SeedEngineFirm.Proof.HonestSearch.LevelsSide
import Refine.SeedEngineFirm.Proof.Dispute.Folds
import Refine.SeedEngineFirm.Proof.Dispute.Gap
import Refine.SeedEngineFirm.Proof.Dispute.TieSums
/-! # The sums of steps 2 and 5 can be cut -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute.Ends
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len A n : ℕ} {log : ℕ → ℕ → Bytes} {W : Walk R}
open Refine.SeedEngine.Batch.Check.Proof

namespace Sides
variable (h : Setting C I v len log A)
include h
theorem order_line {i : ℕ} (hi : i ∈ Slots.order v.t) : i < v.P.lines.val.length := by
  rcases List.mem_append.1 hi with m | m
  exacts [(h.ht.small i m).1, (h.ht.whole i m).1]
theorem order_count : ((Slots.order v.t).map fun i => (line v.P i).count.val).sum < cap :=
  lt_of_le_of_lt (List.sum_le_sum fun i _ => by nlinarith) h.ht.size
theorem at_line {k : ℕ} {l} (hk : (lines C v)[k]? = some l) : AtLine C v.P l := by
  have lt : k < (Slots.order v.t).length := lines_length (C := C) ▸ (List.getElem?_eq_some_iff.1 hk).1
  obtain rfl := Option.some.inj ((lines_at lt).symm.trans hk)
  have ht := h.ht
  have m := Slots.order_mem lt
  obtain ⟨⟨j, e⟩, -⟩ := h.test.drawn
  obtain ⟨-, -, g⟩ := Slots.weights_facts h.laws.toLaws ht e
  obtain ⟨g1, g2⟩ := g k lt
  have f := h.facts.lines _ (order_line h m)
  refine ⟨f.1, f.2.2.1, lt_of_le_of_lt (List.single_le_sum (by simp) _ (List.mem_map.2 ⟨_, m, rfl⟩)) (order_count h), ?_⟩
  by_cases c : k < v.t.small.val.length
  · have s := ht.small _ (Slots.small_mem c)
    rw [Slots.takes_small c] at g1 g2
    refine .inr ⟨s.2.1, by simp [Slots.ringAt, c], s.2.2, fun d a ha => ?_, f.2.2.2.2.1, by simp only [List.length_drop]; omega⟩
    dsimp only at d ⊢
    rw [getD_drop]
    exact g2 a (by rwa [d])
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c)
    have hn : n < v.t.whole.val.length := by rw [Slots.order_length] at lt; omega
    have s := ht.whole _ (Slots.whole_mem hn)
    rw [Slots.takes_whole ht h.laws.unshifted.1 hn] at g1
    exact .inl ⟨s.2.1, by simp [Slots.ringAt], s.2.2.1, s.2.2.2, by simp only [List.length_drop]; omega⟩
theorem lines_mem {l} (hl : l ∈ lines C v) : AtLine C v.P l := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
  exact at_line h (List.getElem?_eq_getElem hk)
theorem lines_count : ((lines C v).map (·.2.1.count.val)).sum < cap := by
  have := order_count h
  rw [← Slots.map_order] at this
  simpa [lines, Slots.weighed, Function.comp_def] using this
theorem lineTerms_ok {l} (hl : AtLine C v.P l) {n : ℕ} (hn : n < v.P.terms.slots.val) :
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
theorem claim_ok {s : ℕ} (hs : s < v.P.terms.slots.val) :
    (claim C v s).terms.length ≤ 81 ^ 7 ∧ ∀ x ∈ (claim C v s).terms, Named C v.toSeen x.1 := by
  have e : (claim C v s).terms = (lines C v).flatMap (lineTerms C v s) := rfl
  rw [e]
  refine ⟨?_, fun x hx => ?_⟩
  · have := lines_count h
    rw [List.length_flatMap]
    refine (List.sum_le_sum fun l m => (lineTerms_ok h (lines_mem h m) hs).1).trans ?_
    rw [List.sum_map_mul_left]
    rw [cap_eq] at this
    omega
  · obtain ⟨l, m, hx⟩ := List.mem_flatMap.1 hx
    exact (lineTerms_ok h (lines_mem h m) hs).2 x hx
theorem prods_ok (left : Bool) (ρ : ℕ → R) (s : ℕ) (w : Prop) {m} (hm : ∀ l ∈ m, AtLine C v.P l) (a : ℕ) :
    (inTurn wideAt (prodTerms C left ρ) a (prods s w m)).length ≤ ((prods s w m).map wideAt).sum ∧
      ∀ x ∈ inTurn wideAt (prodTerms C left ρ) a (prods s w m), Named C v.toSeen x.1 := by
  refine inTurn_facts _ _ (fun x hx a => ?_) a
  obtain ⟨l, hl, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  have al := hm l (List.mem_of_mem_filter (List.mem_of_mem_filter hl))
  obtain ⟨⟨p1, p2, p3⟩, q1, q2, q3⟩ := (line_sizes h.framed al.ok).2.1 p hp
  refine ⟨?_, fun y hy => ?_⟩
  · simp only [prodTerms, List.length_map, List.length_range, wideAt, al.width h.laws]
    split
    exacts [le_rfl, le_mul_upto _ h.laws.pack.2.1]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    cases left
    exacts [⟨q1, q3 ▸ List.mem_range.1 hi, q2 ▸ al.cls h.laws⟩, ⟨p1, p3 ▸ List.mem_range.1 hi, p2 ▸ al.cls h.laws⟩]
theorem dots_ok (left : Bool) (ρ : ℕ → R) (s : ℕ) {m} (hm : ∀ l ∈ m, AtLine C v.P l) (a : ℕ) :
    (inTurn dotSize (dotTerms C v left ρ) a (dotsOf C s m)).length ≤ total mostOf m ∧
      ∀ x ∈ inTurn dotSize (dotTerms C v left ρ) a (dotsOf C s m), Named C v.toSeen x.1 := by
  have := inTurn_facts dotSize (dotTerms C v left ρ) (p := fun x => Named C v.toSeen x.1)
    (c := fun a => max a.2.rows.val a.2.cols.val * a.2.inner.val * a.2.outer.val) (l := dotsOf C s m) (fun x hx a => ?_) a
  · refine ⟨this.1.trans ?_, this.2⟩
    clear this hm
    induction m with
    | nil => simp [dotsOf]
    | cons l m ih =>
      rw [← List.singleton_append, dotsOf_append, total_append, List.map_append, List.sum_append, dotsOf_one]
      refine Nat.add_le_add ?_ ih
      split
      swap
      · simp
      cases e : l.2.1.dot with
      | none => simp
      | some d => by_cases c : Swaps d C.pack <;> simp [total, mostOf, e, asRead, c, swapped, max_comm]
  obtain ⟨l, hl, hx⟩ := List.mem_filterMap.1 hx
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hx
  have al := hm l (List.mem_of_mem_filter hl)
  obtain ⟨r, -⟩ := al.kind.resolve_left fun k => by simp [hd] at k
  obtain ⟨-, -, -, -, -, s1, s2⟩ := read_sizes h.laws al.ok r hd
  refine ⟨(flatMap_le (n := (asRead d C.pack).outer.val) fun k _ => ?_).trans (Nat.mul_le_mul_right _ ?_), fun y hy => ?_⟩
  · simp only [dotEntry]
    cases Batch.entryOf .. <;> simp
  · rw [List.length_range]
    exact Nat.mul_le_mul_right _ (by split <;> simp)
  · obtain ⟨k, -, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨e, he, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    have := (Dots.block_lt (entryOf_lt (Option.mem_toList.1 he)) (List.mem_range.1 hi)).trans_le (Nat.div_mul_le_self ..)
    cases left
    exacts [⟨s2.1, this, s2.2.1 ▸ al.cls h.laws⟩, ⟨s1.1, this, s1.2.1 ▸ al.cls h.laws⟩]
theorem totals_lt (s : ℕ) : total (groupsOf C s) (lines C v) < cap ∧ total (wholesOf s) (lines C v) < cap := by
  have p0 := h.laws.pack.2.1
  simp only [total_lines]
  refine ⟨?_, ?_⟩ <;> refine lt_of_le_of_lt (List.sum_le_sum fun i _ => ?_) h.ht.size <;> rw [mul_add]
  · have := Nat.mul_le_mul_right (line v.P i).form.products.val.length (upto_le (line v.P i).count.val p0)
    unfold groupsOf; split <;> omega
  · unfold wholesOf; split <;> omega
theorem side_ok (left : Bool) (s : ℕ) : (side C v left s).terms.length ≤ 81 ^ 7 ∧ ∀ x ∈ (side C v left s).terms, Named C v.toSeen x.1 := by
  have all : ∀ l ∈ lines C v, AtLine C v.P l := fun _ => lines_mem h
  obtain ⟨e1, e2, -⟩ := sums_eq h.laws s all
  obtain ⟨t1, t2⟩ := totals_lt h s
  have t3 : total mostOf (lines C v) < cap := by rw [total_lines]; exact h.test.size.2
  have t4 := Nat.mul_le_mul h.laws.pack.2.2 t1.le
  have t5 := tested_le h.ht
  have t6 : (Slots.lastsIn v.t s).length ≤ v.t.lasts.val.length := List.length_filter_le ..
  rw [side_raw]
  generalize reach C v _ _ = ρ
  refine ⟨?_, fun x hx => ?_⟩
  · have a1 := (prods_ok h left ρ s False all 0).1
    have a2 := (prods_ok h left ρ s True all ((prods s False (lines C v)).map wideAt).sum).1
    have a3 := (dots_ok h left ρ s all (((prods s False (lines C v)).map wideAt).sum + ((prods s True (lines C v)).map wideAt).sum)).1
    rw [tested] at t5
    rw [cap_eq] at *
    simp only [List.length_append]
    split <;> simp only [List.length_map, List.length_nil] <;> omega
  · simp only [List.mem_append] at hx
    rcases hx with ((m | m) | m) | m
    exacts [(prods_ok h left ρ s False all _).2 x m, (prods_ok h left ρ s True all _).2 x m, (dots_ok h left ρ s all _).2 x m, by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_ite_nil_right.1 m).2
      obtain ⟨-, ⟨w1, w2, w3⟩, -⟩ := h.ht.lasts.2.2.2 a (List.mem_of_mem_filter ha)
      exact ⟨w1, w3 ▸ Nat.one_pos, w2 ▸ rfl⟩]
/-- With levels, points modulo 2^n are held in all bits. -/
theorem leaf_levels (h0 : v.t.levels.val ≠ []) {t : At × R} (ht : Named C v.toSeen t.1) : Leaf C v 23 t := by
  obtain ⟨a, x⟩ := t
  cases a with
  | carried k => exact ⟨ht, fun y hy f => fits_mul h hy f _, cost_le ..⟩
  | lane w i =>
    obtain ⟨c, e, -⟩ := h.batch.tally
    have lt : v.test < c.tests.val.length := by simpa [e] using h.tested.1
    have folds := h.ordered.slotted.levels c (by simp [e]) v.t (by
      rw [View.t, e, List.getElem!_cons_zero, getElem!_pos c.tests.val _ lt]; exact List.getElem_mem _)
      fun z => h0 (List.length_eq_zero_iff.1 (by rw [h.ht.levels.1, z]; rfl))
    refine leaf_plain h _ ht (fun n _ => ?_) (cost_le ..)
    rw [held, if_pos folds, checkBits, h.firm.kind.2.2.2.1]
    exact le_max_right ..
theorem leaf_tie {w i m} (x : R) (hw : w < v.P.nodes.val.length) (hi : i < (node v.P w).count.val) (r : (node v.P w).ring = tieRing m)
    (g : gapRing m = C.whole) : Leaf C v 15 (.lane w i, x) :=
  leaf_plain h _ ⟨hw, hi, r ▸ (gap_sizes h.laws g).2.2⟩ (fun n e => by rw [r, tieRing] at e; split at e <;> cases e)
    (cost_narrow h hw (by rw [r, tieRing]; split <;> exact id))
theorem gap_ok (lk : LinkOk v.P) (a s : ℕ) : (gap C v a s).terms.length ≤ 81 ^ 11 ∧ ∀ t ∈ (gap C v a s).terms, Leaf C v 15 t := by
  have mem (u : Sums) (hu : u ∈ if s = 0 then ((dealers v.P).filter (·.owner.val = a)).flatMap fun d =>
      d.sums.val.filter fun u => gapRing u.modulus.val = C.whole else []) :
      IsWire v.P u.nu.val (tieRing u.modulus.val) (sumCount u.modulus.val) ∧ gapRing u.modulus.val = C.whole := by
    obtain ⟨d, hd, m⟩ := List.mem_flatMap.1 (List.mem_ite_nil_right.1 hu).2
    obtain ⟨m1, m2⟩ := List.mem_filter.1 m
    exact ⟨((lk.dealers d (List.mem_of_mem_filter hd)).sums u m1).1, of_decide_eq_true m2⟩
  refine ⟨?_, fun t m => ?_⟩
  · have l1 := lk.lengths.1
    have l2 := lk.lengths.2.2.1
    have a1 : (if s = 0 then ((dealers v.P).filter (·.owner.val = a)).flatMap fun d =>
        d.sums.val.filter fun u => gapRing u.modulus.val = C.whole else []).length ≤ cap * 2 := by
      split
      · exact (flatMap_le fun d hd => (List.length_filter_le ..).trans (Link.sums_length (lk.dealers d (List.mem_of_mem_filter hd)))).trans
          (Nat.mul_le_mul_right _ ((List.length_filter_le ..).trans l1.le))
      · simp
    rw [gap, List.length_append]
    refine (Nat.add_le_add ((flatMap_le (n := 20) fun u hu => ?_).trans (Nat.mul_le_mul_right _ a1))
      ((flatMap_le (n := cap) fun i hi => ?_).trans (Nat.mul_le_mul_right _ ((List.length_filter_le ..).trans (by simpa using l2.le))))).trans
      (by rw [cap_eq]; norm_num)
    · simp only [List.length_map, List.length_range, (mem u hu).1.2.2, sumCount]
      split <;> omega
    · refine le_trans ?_ (lk.ties i (List.mem_range.1 (List.mem_of_mem_filter hi))).1.le
      rw [tied, ← List.zipIdx_map_fst 0 (sides v.P i), List.map_map, List.length_flatMap, List.zipIdx_map_fst]
      exact List.sum_le_sum fun x _ => by split <;> simp
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨u, hu, m⟩ := List.mem_flatMap.1 m
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 m
      exact leaf_tie h _ (mem u hu).1.1 (List.mem_range.1 hk) (mem u hu).1.2.1 (mem u hu).2
    · obtain ⟨i, hi, m⟩ := List.mem_flatMap.1 m
      obtain ⟨u, hu, m⟩ := List.mem_flatMap.1 m
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (List.mem_ite_nil_right.1 m).2
      obtain ⟨i1, i2⟩ := List.mem_filter.1 hi
      obtain ⟨w1, w2⟩ := (lk.ties i (List.mem_range.1 i1)).2 _ (List.fst_mem_of_mem_zipIdx hu)
      exact leaf_tie h _ w1 (List.mem_range.1 hk) w2 (of_decide_eq_true i2).1.1
end Sides
open Sides

theorem good_side (h : Setting C I v len log A) (h0 : v.t.levels.val ≠ []) {kind s y}
    (hk : kind ≤ 1 ∧ (∃ a ∈ v.t.lasts.val, a.slot.val = s) ∨ kind = 2 ∧ s < v.P.terms.slots.val) (hy : ByRank v.P y) (no : ¬ Fits C v y) :
    Good C v 2 (cut C v W kind s 0 y) := by
  rcases hk with ⟨k, a, ha, e⟩ | ⟨rfl, hs⟩
  · have ne : Slots.lastsIn v.t s ≠ [] := List.ne_nil_of_mem (List.mem_filter.2 ⟨ha, by simpa using e⟩)
    obtain ⟨a1, a2⟩ := side_ok h (kind = 0) s
    exact good_cut h (k := 6) (by rw [sumOf, if_pos k, if_neg ne]) hy no a1 (by omega) fun t m => leaf_levels h h0 (a2 t m)
  · obtain ⟨a1, a2⟩ := claim_ok h hs
    exact good_cut h (k := 6) (by simp [sumOf, hs]) hy no a1 (by omega) fun t m => leaf_levels h h0 (a2 t m)
theorem good_tie (h : Setting C I v len log A) (h0 : v.t.gap.val ≠ []) {x y} (m : x ∈ tieSums C v) (hy : ByRank v.P y) (no : ¬ Fits C v y) :
    Good C v 2 (cut C v W x.1 x.2.1 x.2.2 y) := by
  have l := h.test.parts.2.2 h0
  have lk : LinkOk v.P := by
    have a := h.batch.link
    have b := h.rules.link
    split at b
    · next c => rw [if_pos c] at a; exact a.1
    · rw [show v.link = none from b] at l; cases l
  rcases List.mem_append.1 m with m | m
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 m
    obtain ⟨a1, a2⟩ := gap_ok h lk a.1 a.2
    exact good_cut h (k := 10) (by simp [sumOf, gaps_within ha, l]) hy no a1 (by omega) a2
  · obtain ⟨F, m⟩ := List.mem_ite_nil_right.1 m
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 m
    have lt := List.mem_range.1 ha
    obtain ⟨-, -, -, ⟨w1, w2, -⟩, -⟩ := h.batch.search.sums.2.2.1 _ (bang_mem lt)
    refine good_cut h (k := 5) (c := 15) ((if_neg (by omega)).trans ((if_neg (by omega)).trans ((if_neg (by omega)).trans ((if_neg (by omega)).trans
      (if_pos ⟨rfl, lt, F, l⟩))))) hy no ?_ (by omega) fun t m => ?_
    · rw [List.length_map, List.length_range]
      exact le_trans (h.framed.nodes _ w1).2.2.1.le (by rw [cap_eq]; norm_num)
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 m
      exact leaf_tie h (m := 0) _ w1 (List.mem_range.1 hk) w2 F.symm

end Refine.SeedEngineFirm.Dispute.Ends
