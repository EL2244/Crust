import Refine.SeedEngineFirm.Proof.Honest.Track.First
/-! # The errors of the first claims add up to zero -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Track
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Tallied)
open Slots (Claims head TestOk LineOk)
open Finset hiding fold
variable {R T : Type} [CommRing R] {C : Field R T} {pt slot : ℕ → R} {P : Plan} {t : Test}
open Slots (smalls wholes claim smallAt)
variable {x : ℕ → Mem} {v : Mem} {l : Line × List R} {w : List R} {s : ℕ}

theorem kill {c a y : R} (hc : c ∣ a) (h : c * y = 0) : a * y = 0 := by
  obtain ⟨u, rfl⟩ := hc
  rw [mul_right_comm, h, zero_mul]
theorem cell_lt {a n b m : ℕ} (ha : a < n) (hb : b < m) : a * m + b < n * m :=
  lt_of_lt_of_le (by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hb _) (Nat.mul_le_mul_right _ ha)
theorem dot_zeros {α : Type} (l : List α) (g : α → R) : dot (l.map g) (l.map fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.map_cons, dot, List.zipWith_cons_cons, List.sum_cons, mul_zero, zero_add]; exact ih
/-- The entries of a star have the weighted sum of its rows as their inner product. -/
theorem dot_star {y : ℕ → Vec} (h : ∀ a ∈ l.1.form.star, ∃ p, (C.lanes (y a.2.val)).length = 256 * p) :
    dot (Slots.starLefts C y l) (starRights C.toChecks y l) = ∑ i ∈ range l.1.count.val, rowWeight (C.on l.1) l i *
      l.1.form.star.elim 0 fun a => (starOf l.1.count.val (C.lanes (y a.1.val)) (C.lanes (y a.2.val))).getD i 0 := by
  unfold Slots.starLefts starRights
  cases c : l.1.form.star with
  | none => simp [dot]
  | some a =>
    obtain ⟨p, len⟩ := h a c
    simp only [Option.toList_some, List.flatMap_singleton, Option.elim_some]
    rw [dot_getD _ _ (n := 256 * p) (by simp [len]), sum_congr rfl fun k hk => by rw [len, getD_range_map, if_pos (mem_range.1 hk)],
      sum_congr rfl (s₂ := range l.1.count.val) fun i hi => by
        rw [starOf, getD_range_map, if_pos (mem_range.1 hi), len], Nat.mul_div_cancel_left _ (by omega),
      Nat.mul_comm 256, SeedEngine.Proof.Check.sum_blocks]
    simp only [starAt, sum_mul, mul_sum]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b hb => sum_congr rfl fun i _ => ?_
    have hb := mem_range.1 hb
    rw [show (k * 256 + b) % 256 = b by omega, show (k * 256 + b) / 256 = k by omega, show k * 256 + b = 256 * k + b by omega]
    ring
/-- The weighted rows of a small line. -/
def full (C : Field R T) (v : Mem) (l : Line × List R) : R := l.1.dot.elim (∑ i ∈ range l.1.count.val, rowWeight (C.on l.1) l i * row (C.on l.1) v l.1 i)
  fun d => overLanes C.basis d C.pack l.2 fun i => dotAt (C.on l.1) v d i + plain (C.on l.1) v l.1 i

section Rows
variable (L : Sited C pt slot P) (ht : TestOk C P t) (h : RowsOn C pt slot P t x v)
include L ht h
theorem star_length {i} (hi : i ∈ nats t.small.val) {a} (e : (line P i).form.star = some a) :
    (C.lanes (v.points a.2.val)).length = (node P a.2.val).count.val := by
  obtain ⟨-, r, sl⟩ := ht.small i hi
  obtain ⟨b, eb⟩ := Option.ne_none_iff_exists'.1 sl
  exact lanes_small (L.apart _ r) _ ▸ ((row_of ht h (List.mem_append_left _ hi) eb).star e).2.1
theorem small_sum (hl : l ∈ smalls C P t w) : (if t.blocks.val = [] then 0 else dot (lefts (C.on l.1) v.points l) (rights (C.on l.1) v.points l) +
      dot (Slots.starLefts C v.points l) (starRights C.toChecks v.points l)) + dot (dotLefts C.toChecks v.points l) (dotRights C.toChecks v.points l) +
      (Slots.ownRows C t v false l + dotPlain (C.on l.1) v l) = full C v l := by
  obtain ⟨i, mi, e, m, r, ok, a, ea, -⟩ := small_facts L ht hl
  have form := ok.2.2.2
  rw [ea] at form
  unfold full Slots.ownRows dotPlain dotLefts dotRights Slots.InRows
  cases c : l.1.dot with
  | some d =>
    obtain ⟨-, -, -, k1, k2, -⟩ := ok.2.1 d c
    simp only [lefts, Slots.starLefts, k1, k2, Option.toList_some, List.flatMap_singleton, Option.elim_some, over_add]
    rw [Dots.joins R C.basis d C.pack l.2 fun a => C.lanes (v.points a)]
    simp only [List.flatMap_nil, Option.toList_none, dot, List.zipWith_nil_left, List.sum_nil, add_zero, ite_self, zero_add, reduceCtorEq, if_false]
    rfl
  | none =>
    by_cases h0 : t.blocks.val = []
    · simp [h0, dot]
    have row : Row C pt slot P t x v l.1 a.val := e ▸ row_of ht h m (e ▸ ea)
    have k := dot_small (C := C.on l.1) (x := v) (l := l) L.pack rfl fun p hp => le_of_eq <|
      (lanes_small r _ ▸ (row.pair hp).1.1).trans (form.2.1.2.2 _ (Slots.pair_mem hp).1).2.2
    rw [if_neg h0, dot_star fun b eb => by
      obtain ⟨p, wb, -⟩ := form.2.1.1 b eb
      exact ⟨p, (star_length L ht h mi (e ▸ eb)).trans wb.2.2⟩, eq_sub_of_add_eq k]
    simp only [rowSum, h0, false_and, if_false, if_true, Option.toList_none, List.flatMap_nil, dot, List.zipWith_nil_left, List.sum_nil,
      Option.elim_none, add_zero, ← sum_add_distrib, ← sum_sub_distrib, Bool.false_eq_true]
    exact sum_congr rfl fun i _ => by simp only [Check.row, productsAt, Field.on]; ring
omit h in
theorem whole_sum (hl : l ∈ wholes C P t w) : (if Check.inSlot s l then dot (lefts C.toChecks v.points l) (rights C.toChecks v.points l) else 0) +
      linearIn C.toChecks v s l = match l.1.slot with
    | some a => if a.val = s then ∑ i ∈ range l.1.count.val, rowWeight C.toChecks l i * row C.toChecks v l.1 i else 0
    | none => rowWeight C.toChecks l 0 * row C.toChecks v l.1 s := by
  obtain ⟨i, -, -, -, r, ok, -, -, st⟩ := whole_facts L ht hl
  have k := ok.2.2.2
  unfold linearIn
  cases e : l.1.slot with
  | none => rw [e] at k; simp [lefts, row, k.2.1, st, dot]
  | some a =>
    simp only [slot_of e]
    split
    · rw [lefts, rights, dot_flatMap _ _ _ (by simp), List.map_congr_left (g := fun p => ∑ i ∈ range l.1.count.val, rowWeight C.toChecks l i *
        (entry C.toChecks l.1 (v.points p.1.val) i * entry C.toChecks l.1 (v.points p.2.val) i)) fun p _ => ?_, sum_swap, ← sum_add_distrib]
      · exact sum_congr rfl fun i _ => by rw [row, st, Option.elim_none, add_zero, mul_add]
      · rw [Check.Proof.dot_range, width, if_neg (r ▸ L.ne.symm)]
        exact sum_congr rfl fun i _ => mul_assoc ..
    · exact add_zero 0
omit L ht h in
theorem pack_dvd (y : Mem) (stars : Bool) (now : ℕ → Vec) : C.pack ∣ (claim C P t y w stars s now).xs.length := by
  simp only [claim, List.length_flatMap]
  refine List.dvd_sum fun n hn => ?_
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hn
  rw [lefts_length, width, if_pos (show l.1.ring = (C.on l.1).small from rfl), Nat.mul_assoc]
  exact Nat.dvd_mul_right ..
/-- The error of the claim of a slot is the weighted sum of the rows and parts in it. -/
theorem claim_error : (claim C P t v w false s v.points).error C.toChecks =
    ((smalls C P t w).map fun l => partsIn (C.on l.1) P v s l + if Check.inSlot s l then full C v l else 0).sum +
    ((wholes C P t w).map fun l => match l.1.slot with
      | some a => if a.val = s then ∑ i ∈ range l.1.count.val, rowWeight C.toChecks l i * row C.toChecks v l.1 i else 0
      | none => rowWeight C.toChecks l 0 * row C.toChecks v l.1 s).sum := by
  have dl : ∀ l : Line × List R, (dotLefts C.toChecks v.points l).length = (dotRights C.toChecks v.points l).length := fun l => by simp only [dot_lengths]
  have ll : ∀ (D : Checks R) l, (lefts D v.points l).length = (rights D v.points l).length := fun D l => by rw [lefts_length, rights_length]
  rw [error_eq _ (pack_dvd ..), ← List.map_congr_left fun l hl => whole_sum (v := v) (s := s) L ht hl, List.map_congr_left (l := smalls C P t w)
    (g := fun l => (if Check.inSlot s l then if t.blocks.val = [] then 0 else dot (lefts (C.on l.1) v.points l) (rights (C.on l.1) v.points l) +
      dot (Slots.starLefts C v.points l) (starRights C.toChecks v.points l) else 0) + (if Check.inSlot s l then
      dot (dotLefts C.toChecks v.points l) (dotRights C.toChecks v.points l) else 0) + smallAt C P t v false s l) fun l hl => by
      obtain ⟨i, -, -, -, -, -, a, ea, -⟩ := small_facts L ht hl
      rw [Slots.small_at _ _ _ (show l.1.slot ≠ none by simp [ea]), ← small_sum L ht h hl]
      split <;> ring]
  simp only [claim, List.sum_append, List.sum_map_add, ← sum_filter']
  rw [dot_append (by simp only [List.length_flatMap, Slots.star_lengths]), dot_append (by simp only [List.length_flatMap, ll]),
    dot_append (by simp only [List.length_flatMap, dl]), dot_zeros, dot_flatMap _ _ _ fun l => ll _ l, dot_flatMap _ _ _ (Slots.star_lengths _),
    dot_flatMap _ _ _ (ll _), dot_flatMap _ _ _ dl]
  by_cases h0 : t.blocks.val = [] <;> simp [h0, List.sum_map_add] <;> ring
theorem errors_zero (hr : RowsHold C P t v) (hw : ∀ l ∈ smalls C P t w, Fed C l) :
    ∑ s ∈ range P.terms.slots.val, (claim C P t v w false s v.points).error C.toChecks = 0 := by
  simp only [claim_error L ht h, sum_add_distrib, sum_lists]
  rw [List.sum_eq_zero fun y hy => ?_, List.sum_eq_zero fun y hy => ?_, add_zero] <;> obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hy
  · obtain ⟨i, -, e, m, r, ok, d, p, -⟩ := whole_facts L ht hl
    have k := hr i m
    simp only [← e, ring_whole r] at k
    cases c : l.1.slot with
    | none => simp only [c] at k; simp only [← mul_sum, k.1, mul_zero]
    | some b =>
      simp only [c, r, L.whole.1, p, d, one_mul, List.map_nil, List.sum_nil, add_zero, Option.elim_none] at k
      refine sum_eq_zero fun s _ => ?_
      dsimp only
      split
      exacts [sum_eq_zero fun i hi => by rw [k i (mem_range.1 hi), mul_zero], rfl]
  · obtain ⟨i, -, e, m, r, ok, a, ea, lt⟩ := small_facts L ht hl
    have k := hr i m
    simp only [← e, ring_small r, ea] at k
    have parts : ∑ s ∈ range P.terms.slots.val, partsIn (C.on l.1) P v s l = ∑ i ∈ range l.1.count.val,
        rowWeight (C.on l.1) l i * (l.1.parts.val.map fun b => entry (C.on l.1) l.1 (v.points b.val) i).sum := by
      simp only [partsIn, sum_lists]
      rw [← sum_swap]
      exact congrArg _ (List.map_congr_left fun b mb => by rw [sum_ite_eq, if_pos (mem_range.2 (ok.2.2.1 b mb).2.1)])
    simp only [slot_of ea, sum_ite_eq, if_pos (mem_range.2 lt), parts, full]
    cases c : l.1.dot with
    | none =>
      rw [Option.elim_none, ← sum_add_distrib]
      refine sum_eq_zero fun i hi => ?_
      have := k i (mem_range.1 hi)
      rw [c, Option.elim_none] at this
      rw [← mul_add, add_comm]
      exact kill ((hw l hl).row c ((mem_range.1 hi).trans_le (le_mul_upto _ L.pack))) this
    | some d =>
      obtain ⟨-, -, n, -, -, p, -⟩ := ok.2.1 d c
      simp only [c, p, List.map_nil, List.sum_nil, add_zero, Option.elim_some, n] at k
      simp only [p, List.map_nil, List.sum_nil, mul_zero, sum_const_zero, zero_add, Option.elim_some, overLanes, mul_sum,
        mul_left_comm (l.2.getD _ 0)]
      refine sum_eq_zero fun a ha => sum_eq_zero fun o ho => sum_eq_zero fun b hb => mul_eq_zero_of_right _ (kill (hw l hl _ ?_) (k _ ?_))
      · rw [c]; exact cell_lt (mem_range.1 ha) (mem_range.1 ho)
      · refine cell_lt ?_ (mem_range.1 ho)
        unfold asRead at ha hb
        split <;> rename_i sw <;> simp only [sw, if_true, if_false, swapped, mem_range] at ha hb
        exacts [cell_lt hb ha, cell_lt ha hb]
end Rows
theorem inSlot_range (n : ℕ) (g : ℕ → (ℕ → Vec) → Check.Parts R) (now : ℕ → Vec) :
    inSlot ((List.range n).map g) s now = if s < n then g s now else ⟨[], [], [], [], 0⟩ := by
  unfold inSlot; split <;> simp [*]
theorem first_in (L : Sited C pt slot P) (ht : TestOk C P t) : FirstIn C pt slot P t := fun x v τ i h hr => by
  have lv := fun σ j => Levelled.first (C := C) (P := P) (t := t) (v := v) τ i σ j
  have fd := fun w j (e : Slots.weights C P t τ i = some (w, j)) l => fed (l := l) L e
  unfold Slots.first at lv ⊢
  generalize Slots.weights C P t τ i = o at lv fd ⊢
  cases o with
  | none => exact fun _ => rfl
  | some a =>
    refine ⟨_, fun j => rfl, fun _ _ => by simp, fun now G s => ?_, lv _ a.2 rfl, ?_, fun i hi a e => star_length L ht h hi e⟩
    · simp only [inSlot_range]
      split
      · exact on_claim L ht h (fd _ _ rfl) ‹_› G
      · exact ⟨on_nil, on_nil, on_nil, on_nil, OnCurve.zero ..⟩
    · rw [sum_claims, List.length_map, List.length_range, ← errors_zero L ht h hr (fd _ _ rfl)]
      exact sum_congr rfl fun s hs => by rw [inSlot_range, if_pos (mem_range.1 hs)]

end Refine.SeedEngineFirm.Honest.Track
