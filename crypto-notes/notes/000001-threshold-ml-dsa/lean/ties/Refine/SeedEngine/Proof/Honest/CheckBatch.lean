import Refine.SeedEngine.Proof.Honest.CheckLevels
/-! # The first claims of an honest check -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold
variable {R : Type} [CommRing R] {C : Checks R} {pt slot : ℕ → R} {P : Plan} {f : Folds} {S : ℕ}

/-- The first claim weighs all rows, if the left factors of small lines have no entry past their lanes. -/
theorem weighs_plain (p0 : 0 < C.pack) (ne : C.small ≠ C.whole) (pl : PlainRing C.small ∧ PlainRing C.whole) (si : Simple P)
    (hf : FoldsOk C P f) {x : Mem}
    (hx : ∀ k < f.small.val.length, ∀ p ∈ (line P (order f)[k]!).form.products.val,
      (C.lanes (x.points p.1.val)).length ≤ (line P (order f)[k]!).count.val) : WeighsIn C P f x := fun w slot => by
  have all : ∀ l ∈ smalls C P f w, l.1.slot ≠ none ∧ l.1.ring = C.small ∧
      (∀ p ∈ l.1.form.products.val, (C.lanes (x.points p.1.val)).length ≤ l.1.count.val) ∧ (l.1.dot ≠ none → l.1.form.products.val = []) := fun l hl => by
    obtain ⟨k, hk, e⟩ := mem_smalls hl
    have r := (small_at hf hk).2
    have ok := (hf.lines _ (order_mem (k := k) (by rw [order_length]; omega))).2.2
    refine ⟨fun c => ?_, e ▸ r, e ▸ hx k hk, fun c => absurd (simple_lines si hf hl).1 c⟩
    rw [RowOk, ← e, c, e] at ok
    exact ne (r.symm.trans ok.1)
  rw [claim_error p0 all, summed, List.map_append, List.sum_append, add_left_comm]
  simp only [stars_nil pl hf, List.nil_append]
  rw [dot_flatMap _ _ _ fun l => by rw [lefts_length, rights_length], sum_filter', ← List.sum_map_add]
  congr 1 <;> refine congrArg _ (List.map_congr_left fun l hl => ?_)
  · obtain ⟨a, e⟩ := Option.ne_none_iff_exists'.1 (all l hl).1
    obtain ⟨k, hk, el⟩ := mem_smalls hl
    have st : l.1.form.star = none := el ▸ starless pl hf (order_mem (by rw [order_length]; omega))
    simp only [slotOf, e, Option.elim, rowSum, row, st, add_zero, zero_add, productsAt, if_true, add_comm, own, simple_lines si hf hl,
      Bool.not_false]
  · rw [wholes_eq] at hl
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
    have r := (whole_at hf (List.mem_range.1 hk)).2
    have m := order_mem (f := f) (k := f.small.val.length + k) (by rw [order_length]; have := List.mem_range.1 hk; omega)
    have ok := (hf.lines _ m).2.2
    have st := starless pl hf m
    generalize hl : weighed C P f w (f.small.val.length + k) = l
    have el : line P (order f)[f.small.val.length + k]! = l.1 := by rw [← hl]; rfl
    have sl := si.lines _ (line_eq (whole_at hf (List.mem_range.1 hk)).1 ▸ List.getElem_mem _)
    rw [el] at r ok st sl
    unfold RowOk at ok
    simp only [linearIn, inSlot, partsIn, sl, List.map_nil, List.sum_nil, zero_add]
    split at ok
    · next a e =>
      simp only [e, Option.elim, beq_iff_eq]
      split
      · rw [lefts, rights, dot_flatMap _ _ _ (by simp), List.map_congr_left (g := fun p => ∑ i ∈ range l.1.count.val,
          rowWeight C l i * (entry C l.1 (x.points p.1.val) i * entry C l.1 (x.points p.2.val) i)) fun p _ => ?_, sum_swap, ← sum_add_distrib]
        · exact sum_congr rfl fun i _ => by rw [row, st, Option.elim_none, add_zero, mul_add]
        · rw [dot_range, width, if_neg (r ▸ ne.symm)]
          exact sum_congr rfl fun i _ => mul_assoc ..
      · exact add_zero 0
    · next e => simp [e, lefts, row, ok.2.2.1, st, dot]

/-- Each weighted line is a line of the ring. -/
theorem mem_lines {w : List R} {l} (h : l ∈ smalls C P f w ++ wholes C P f w) : ∃ i ∈ order f, l.1 = line P i := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨k, hk, e⟩ := mem_smalls h
    exact ⟨_, order_mem (by rw [order_length]; omega), e⟩
  · rw [wholes_eq] at h
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
    exact ⟨_, order_mem (by rw [order_length]; have := List.mem_range.1 hk; omega), rfl⟩

theorem sum_lists {α : Type} (l : List α) (n : ℕ) (G : ℕ → α → R) :
    ∑ s ∈ range n, (l.map (G s)).sum = (l.map fun a => ∑ s ∈ range n, G s a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

section Lines
variable (L : Sited C pt slot P)
include L
theorem on_entry {ring c s d y v} (h : Shares P ring c s S d y v) (K : Line) (i : ℕ) :
    OnCurve pt (slot s) S d (fun j => entry C K (y j) i) (entry C K v i) := by
  unfold entry
  split
  · exact ((L.reads h).2 i).1
  · exact ((L.reads h).2 i).2
/-- The factors of the products of some lines. -/
theorem on_factors {s d} {now : ℕ → ℕ → Vec} {v : ℕ → Vec} (ls : List (Line × List R))
    (h : ∀ l ∈ ls, ∀ p ∈ l.1.form.products.val, (∃ ring c, Shares P ring c s S d (fun j => now j p.1.val) (v p.1.val)) ∧
      ∃ ring c, Shares P ring c s S d (fun j => now j p.2.val) (v p.2.val)) :
    ListOn pt slot S s d (fun j => ls.flatMap (lefts C (now j))) (ls.flatMap (lefts C v)) ∧
      ListOn pt slot S s d (fun j => ls.flatMap (rights C (now j))) (ls.flatMap (rights C v)) :=
  ⟨on_flatMap _ fun l hl => on_flatMap _ fun p hp => on_map _ fun i _ => by
      obtain ⟨_, _, a⟩ := (h l hl p hp).1
      exact (on_entry L a l.1 i).mul_left _,
    on_flatMap _ fun l hl => on_flatMap _ fun p hp => on_map _ fun i _ => by
      obtain ⟨_, _, a⟩ := (h l hl p hp).2
      exact on_entry L a l.1 i⟩

variable (hf : FoldsOk C P f) {x : ℕ → Mem} {v : Mem} (h : RowsOn C pt slot P f S x v) {w : List R} {s : ℕ}
include hf h
/-- The factors of a line in slot s. -/
theorem line_factors {l} (hl : l ∈ smalls C P f w ++ wholes C P f w) (hs : inSlot s l = true) :
    ∀ p ∈ l.1.form.products.val, (∃ ring c, Shares P ring c s S P.terms.f.val (fun j => (x j).points p.1.val) (v.points p.1.val)) ∧
      ∃ ring c, Shares P ring c s S P.terms.f.val (fun j => (x j).points p.2.val) (v.points p.2.val) := fun p hp => by
  obtain ⟨i, hi, e⟩ := mem_lines hl
  have a := h.1 i hi
  have ok := (hf.lines i hi).2.2
  simp only [← e, RowOk] at a ok
  unfold inSlot at hs
  cases c : l.1.slot with
  | none => simp [c] at ok; simp [ok.2.2.1] at hp
  | some b =>
    simp only [c] at a hs
    obtain rfl : b.val = s := by simpa using hs
    exact ⟨⟨_, _, a.1 _ (List.mem_append_left _ (formWires_mem hp).1)⟩, _, _, a.1 _ (List.mem_append_left _ (formWires_mem hp).2)⟩
theorem on_linear (hs : s < P.terms.slots.val) {l} (hl : l ∈ smalls C P f w ++ wholes C P f w) :
    OnCurve pt (slot s) S P.terms.f.val (fun j => linearIn C (x j) s l) (linearIn C v s l) := by
  obtain ⟨i, hi, e⟩ := mem_lines hl
  have a := h.1 i hi
  have ok := (hf.lines i hi).2.2
  simp only [← e, RowOk] at a ok
  unfold linearIn
  cases c : l.1.slot with
  | none =>
    simp only [c] at a ok
    obtain ⟨r, -, -, -, e1, e2, b, e3, -⟩ := ok
    have e3 : l.1.form.linear = some b := e3
    simp only [plain, e1, e2, e3, Option.elim, sub_zero, entry, if_neg (r ▸ L.ne.symm : ¬ l.1.ring = C.small)]
    exact (a b e3 s hs).mul_left _
  | some b =>
    simp only [c] at a
    dsimp only
    split
    · next e' =>
      subst e'
      refine OnCurve.sum _ fun k _ => OnCurve.mul_left (OnCurve.sub (OnCurve.sub ?_ ?_) ?_) _
      · cases c1 : l.1.form.linear with
        | none => exact OnCurve.zero ..
        | some u => exact on_entry L (a.1 _ (List.mem_append_left _ (by simp [formWires, c1]))) ..
      · cases c1 : l.1.wire with
        | none => exact OnCurve.zero ..
        | some u => exact on_entry L (a.1 _ (List.mem_append_right _ (by simp [c1]))) ..
      · cases c1 : l.1.public with
        | none => exact OnCurve.zero ..
        | some u => exact (OnCurve.const _ _ _ _ _).congr (fun j hj => by simp only [Option.elim, a.2 u c1 j hj]) rfl
    · exact OnCurve.zero ..
theorem on_claim (hs : s < P.terms.slots.val) (h0 : s = 0 ∨ f.last = none) {now : ℕ → ℕ → Vec}
    (hn : ∀ l ∈ (smalls C P f w).filter (inSlot s), ∀ p ∈ l.1.form.products.val,
      (∃ ring c, Shares P ring c s S P.terms.f.val (fun j => now j p.1.val) (v.points p.1.val)) ∧
      ∃ ring c, Shares P ring c s S P.terms.f.val (fun j => now j p.2.val) (v.points p.2.val)) :
    PartsOn pt slot S s P.terms.f.val (fun j => claimIn C P f (x j) w s (now j)) (claimIn C P f v w s v.points) := by
  have a := on_factors L _ hn
  have b := on_factors L ((wholes C P f w).filter (inSlot s)) fun l hl =>
    line_factors L hf h (List.mem_append_right _ (List.mem_filter.1 hl).1) (List.mem_filter.1 hl).2
  simp only [claimIn, stars_nil L.plain hf, dots_nil L.simple hf, smallIn_simple L.simple hf, ← List.map_append, List.nil_append]
  refine ⟨a.1, a.2, on_append b.1 (on_map _ fun c hc => ?_), on_append b.2 (on_map _ fun _ _ => OnCurve.zero ..),
    (OnCurve.list_sum _ fun l hl => on_linear L hf h hs hl).neg⟩
  have hc : c ∈ f.last := by simpa using hc
  rcases h0 with rfl | h0
  · exact ((L.reads (h.2 c hc)).2 0).2
  · simp [h0] at hc
omit h in
theorem batch_in (h1 : P.parties.folds = true → P.terms.slots.val = 1) : BatchIn C pt slot P f S := fun x v t i h hr => by
  have lv := fun τ j => Levelled.first (C := C) (P := P) (f := f) v t i τ j
  unfold Side.batch at lv ⊢
  generalize C.draw t ((order f).map (takes C P)).sum i = o at lv ⊢
  cases o with
  | none => exact fun _ => rfl
  | some a =>
    have pos : 0 < P.terms.slots.val := by have := hf.further.1; omega
    refine ⟨_, fun j => rfl, ⟨by simp, fun _ _ => by simp⟩, fun now G s => ?_, ?_, ?_⟩
    · cases s with
      | zero =>
        simp only [Side.inSlot, List.getD_cons_zero, ite_self]
        refine on_claim L hf h pos (.inl rfl) fun l hl p hp => ?_
        by_cases h0 : f.blocks.val = []
        · simp only [if_pos h0]
          exact line_factors L hf h (List.mem_append_left _ (List.mem_filter.1 hl).1) (List.mem_filter.1 hl).2 p hp
        · simp only [if_neg h0]
          obtain ⟨k, hk, e⟩ := mem_smalls (List.mem_filter.1 hl).1
          have m : (order f)[k]! ∈ nats f.small.val := by rw [order_small hk]; exact List.mem_map_of_mem (List.getElem_mem hk)
          exact ⟨⟨_, _, G ⟨h0, .inl rfl⟩ _ ⟨_, m, p, e ▸ hp, .inl rfl⟩⟩, _, _, G ⟨h0, .inl rfl⟩ _ ⟨_, m, p, e ▸ hp, .inr rfl⟩⟩
      | succ s =>
        simp only [Side.inSlot, List.getD_cons_succ, List.range'_eq_map_range, List.map_map]
        by_cases hs : s < f.further.val.length
        · have e (g : ℕ → Parts R) : ((List.range f.further.val.length).map g).getD s ⟨[], [], [], [], 0⟩ = g s := by
            simp [List.getD_eq_getElem?_getD, hs]
          simp only [e, Function.comp, Nat.add_comm 1 s]
          refine on_claim L hf h (by have := hf.further.1; omega) (.inr ?_) fun l hl =>
            line_factors L hf h (List.mem_append_left _ (List.mem_filter.1 hl).1) (List.mem_filter.1 hl).2
          have last := hf.last
          cases c : f.last with
          | none => rfl
          | some b => rw [c] at last; have := no_further hf h1 last.1; omega
        · have e (g : ℕ → Parts R) : ((List.range f.further.val.length).map g).getD s ⟨[], [], [], [], 0⟩ = ⟨[], [], [], [], 0⟩ := by
            simp [List.getD_eq_getElem?_getD, not_lt.1 hs]
          simp only [e]
          exact ⟨on_nil, on_nil, on_nil, on_nil, OnCurve.zero ..⟩
    · exact lv _ a.2 rfl
    · have W : WeighsIn C P f v := weighs_plain L.pack L.ne L.plain L.simple hf fun k hk p hp => by
        have m := order_mem (f := f) (k := k) (by rw [order_length]; omega)
        have a := h.1 _ m
        have ok := (hf.lines _ m).2.2
        cases c : (line P (order f)[k]!).slot with
        | none => simp only [RowOk, c] at ok; rw [ok.2.2.1] at hp; cases hp
        | some b => simp only [c] at a; exact (L.reads (a.1 _ (List.mem_append_left _ (formWires_mem hp).1))).1
      have e : ∀ g : ℕ → R, (g 0 :: (List.range' 1 f.further.val.length).map g).sum = ∑ s ∈ range (f.further.val.length + 1), g s := fun g => by
        rw [List.sum_cons, List.range'_eq_map_range, List.map_map, sum_range_succ', add_comm, ← List.sum_toFinset _ List.nodup_range,
          List.toFinset_range]
        simp only [Function.comp, Nat.add_comm 1]
      simp only [ite_self, List.map_cons, List.map_map]
      refine (e fun s => (claimIn C P f v a.1 s v.points).error C).trans ?_
      simp only [W a.1]
      rw [sum_lists]
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hy
      obtain ⟨i, hi, e⟩ := mem_lines hl
      have r := hr i hi
      have lt : i < P.lines.val.length := (List.mem_append.1 hi).elim (fun k => (small_mem hf k).1) fun k => (whole_mem hf k).1
      have sl := L.simple.lines _ (line_eq lt ▸ List.getElem_mem lt : line P i ∈ _)
      rw [← e] at r sl
      simp only [partsIn, sl, List.map_nil, List.sum_nil, zero_add]
      rw [hf.further.2 (List.ne_nil_of_mem hi) (fun e => by simpa [e, PlainRing] using L.plain.2) fun e => by simpa [e, PlainRing] using L.plain.2]
      cases c : l.1.slot with
      | none => simp only [c] at r; simp only [← mul_sum, r, mul_zero]
      | some b =>
        simp only [c] at r
        refine sum_eq_zero fun s _ => ?_
        dsimp only
        split
        · exact sum_eq_zero fun k hk => by rw [r k (mem_range.1 hk), mul_zero]
        · rfl
end Lines
theorem _root_.Refine.SeedEngine.Batch.Proof.batchTracks_holds : BatchTracks := inEach fun _ _ _ _ _ _ _ _ => batch_in

end Refine.SeedEngine.Batch.Check.Proof
