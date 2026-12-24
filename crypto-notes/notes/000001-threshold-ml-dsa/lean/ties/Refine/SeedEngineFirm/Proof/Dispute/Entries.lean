import Refine.SeedEngineFirm.Proof.Dispute.Claim
import Refine.SeedEngineFirm.Proof.Dispute.Table
/-! # The entries of X and Y, and their counts -/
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

/-- The terms of items that lie one after another from place a on. -/
def inTurn {α β : Type} (size : α → ℕ) (g : α → ℕ → List β) : ℕ → List α → List β
  | _, [] => []
  | a, x :: l => g x a ++ inTurn size g (a + size x) l
section
variable {α β : Type} (size : α → ℕ) (g : α → ℕ → List β)
theorem inTurn_append (a : ℕ) (l m : List α) : inTurn size g a (l ++ m) = inTurn size g a l ++ inTurn size g (a + (l.map size).sum) m := by
  induction l generalizing a with
  | nil => simp [inTurn]
  | cons x l ih => simp [inTurn, ih, add_assoc]
theorem inTurn_zip (a : ℕ) (l : List α) : (l.zipIdx.flatMap fun x => g x.1 (a + ((l.take x.2).map size).sum)) = inTurn size g a l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [inTurn_append, ← ih, List.zipIdx_append, List.flatMap_append]
    congr 1
    · exact List.flatMap_congr fun y hy => by rw [List.take_append_of_le_length (List.snd_lt_of_mem_zipIdx hy).le]
    · simp [inTurn]
theorem inTurn_facts {p : β → Prop} {c : α → ℕ} {l : List α} (h : ∀ x ∈ l, ∀ a, (g x a).length ≤ c x ∧ ∀ y ∈ g x a, p y) (a : ℕ) :
    (inTurn size g a l).length ≤ (l.map c).sum ∧ ∀ y ∈ inTurn size g a l, p y := by
  induction l generalizing a with
  | nil => simp [inTurn]
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := ih (fun y hy => h y (by simp [hy])) (a + size x)
    obtain ⟨h3, h4⟩ := h x (by simp) a
    exact ⟨by simp only [inTurn, List.length_append, List.map_cons, List.sum_cons]; omega, fun y hy => (List.mem_append.1 hy).elim (h4 y) (h2 y)⟩
end
abbrev Weighed (R : Type) := Checks R × Line × List R
/-- The products and the dots of the lines m in slot s, their entries and their terms, where ρ gives the factor of an entry. -/
def prods (s : ℕ) (whole : Prop) (m : List (Weighed R)) : List (Weighed R × Wire × Wire) :=
  ((m.filter fun l => inSlot s l.2).filter fun l => IsWhole l.2.1.ring ↔ whole).flatMap fun l => l.2.1.form.products.val.map (l, ·)
def dotsOf (C : Dead R T) (s : ℕ) (m : List (Weighed R)) : List (List R × Dot) :=
  (m.filter fun l => inSlot s l.2).filterMap fun l => l.2.1.dot.map fun d => (l.2.2, asRead d C.pack)
def wideAt (a : Weighed R × Wire × Wire) : ℕ := width a.1.1 a.1.2.1
def dotSize (a : List R × Dot) : ℕ := a.2.inner.val * a.2.outer.val
def prodTerms (C : Dead R T) (left : Bool) (ρ : ℕ → R) (a : Weighed R × Wire × Wire) (first : ℕ) : List (At × R) :=
  (List.range a.1.2.1.count.val).map fun i => (At.lane (if left then a.2.1 else a.2.2).val i, (if left then factor C a.1 i else 1) * ρ (first + i))
def dotEntry (C : Dead R T) (v : View R) (left : Bool) (ρ : ℕ → R) (a : List R × Dot) (first k : ℕ) : List (At × R) :=
  let d := a.2; let o := d.outer.val; let u := if left then d.left else d.right
  (Batch.entryOf u ((node v.P u.wire.val).count.val / o) (k / d.inner.val) (k % d.inner.val)).toList.flatMap fun e => (List.range o).map fun i =>
    (At.lane u.wire.val (e * o + i), (if left then a.1.getD (k / d.inner.val * o + i) 0 else C.basis ^ (k / d.inner.val)) * ρ (first + k % d.inner.val * o + i))
def dotTerms (C : Dead R T) (v : View R) (left : Bool) (ρ : ℕ → R) (a : List R × Dot) (first : ℕ) : List (At × R) :=
  (List.range ((if left then a.2.rows else a.2.cols).val * a.2.inner.val)).flatMap (dotEntry C v left ρ a first)
/-- The groups, the whole products and the entries of the dot of a line. -/
def groupsOf (C : Dead R T) (s : ℕ) (K : Line) : ℕ :=
  if K.slot.elim 0 (·.val) = s ∧ ¬ IsWhole K.ring then upto K.count.val C.pack * K.form.products.val.length else 0
def wholesOf (s : ℕ) (K : Line) : ℕ := if K.slot.elim 0 (·.val) = s ∧ IsWhole K.ring then K.count.val * K.form.products.val.length else 0
def joinsOf (s : ℕ) (K : Line) : ℕ := if K.slot.elim 0 (·.val) = s then K.dot.elim 0 fun d => d.inner.val * d.outer.val else 0
def total (g : Line → ℕ) (m : List (Weighed R)) : ℕ := (m.map fun l => g l.2.1).sum
theorem total_append (g : Line → ℕ) (m m' : List (Weighed R)) : total g (m ++ m') = total g m + total g m' := by simp [total]
theorem total_le (g : Line → ℕ) {m m' : List (Weighed R)} (h : m.Sublist m') : total g m ≤ total g m' := (h.map _).sum_le_sum (by simp)
theorem prods_append (s : ℕ) (w : Prop) (m m' : List (Weighed R)) : prods s w (m ++ m') = prods s w m ++ prods s w m' := by simp [prods]
theorem prods_one (s : ℕ) (w : Prop) (l : Weighed R) :
    prods s w [l] = if l.2.1.slot.elim 0 (·.val) = s ∧ (IsWhole l.2.1.ring ↔ w) then l.2.1.form.products.val.map (l, ·) else [] := by
  by_cases c : l.2.1.slot.elim 0 (·.val) = s <;> by_cases c' : IsWhole l.2.1.ring ↔ w <;> simp [prods, inSlot, c, c']
theorem dotsOf_append (s : ℕ) (m m' : List (Weighed R)) : dotsOf C s (m ++ m') = dotsOf C s m ++ dotsOf C s m' := by simp [dotsOf]
theorem dotsOf_one (s : ℕ) (l : Weighed R) :
    dotsOf C s [l] = if l.2.1.slot.elim 0 (·.val) = s then (l.2.1.dot.map fun d => (l.2.2, asRead d C.pack)).toList else [] := by
  by_cases c : l.2.1.slot.elim 0 (·.val) = s <;> cases e : l.2.1.dot <;> simp [dotsOf, inSlot, c, e]
variable {P : Plan}
theorem AtLine.width (L : Laws C P I) {l} (h : AtLine C P l) :
    width l.1 l.2.1 = if IsWhole l.2.1.ring then l.2.1.count.val else C.pack * upto l.2.1.count.val C.pack := by
  rcases h.kind with ⟨r, e, -⟩ | ⟨r, e, -⟩
  · rw [Check.width, e, if_neg (r ▸ L.unshifted.1.symm), if_pos (r ▸ L.shape.2.2.2.2.2.2.2.1)]
  · rw [Check.width, e, if_neg (L.narrow _ r).1]; exact if_pos rfl
theorem sums_eq (L : Laws C P I) (s : ℕ) {m : List (Weighed R)} (h : ∀ l ∈ m, AtLine C P l) :
    ((prods s False m).map wideAt).sum = C.pack * total (groupsOf C s) m ∧ ((prods s True m).map wideAt).sum = total (wholesOf s) m ∧
      ((dotsOf C s m).map dotSize).sum = total (joinsOf s) m := by
  induction m with
  | nil => simp [prods, dotsOf, total]
  | cons l m ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun x hx => h x (by simp [hx])
    have w := (h l (by simp)).width L
    rw [← List.singleton_append]
    simp only [prods_append, dotsOf_append, total_append, List.map_append, List.sum_append, h1, h2, h3, mul_add, Nat.add_right_cancel_iff, prods_one,
      dotsOf_one, iff_false, iff_true]
    simp only [total, List.map_singleton, List.sum_singleton, groupsOf, wholesOf, joinsOf]
    refine ⟨?_, ?_, ?_⟩ <;> split
    · next c => simp [Function.comp_def, wideAt, w, c.2]; ring
    · simp
    · next c => simp [Function.comp_def, wideAt, w, c.2]; ring
    · simp
    · cases l.2.1.dot <;> simp [dotSize, (read_facts _ _).1, (read_facts _ _).2.1]
    · simp
theorem side_eq (h : OnTest C I u v) (left : Bool) (s : ℕ) : let m := lines C v
    let G := total (groupsOf C s) m; let n := total (wholesOf s) m; let D := total (joinsOf s) m; let ρ := reach C v (C.pack * G) (n + D + 1)
    side C v left s = ⟨inTurn wideAt (prodTerms C left ρ) 0 (prods s False m) ++ inTurn wideAt (prodTerms C left ρ) (C.pack * G) (prods s True m) ++
      inTurn dotSize (dotTerms C v left ρ) (C.pack * G + n) (dotsOf C s m) ++
      (if left then (Slots.lastsIn v.t s).map fun a => (At.lane a.mask.val 0, ρ (C.pack * G + (n + D))) else []), 0⟩ := by
  obtain ⟨h1, h2, h3⟩ := sums_eq h.laws s fun l hl => lines_mem h hl
  dsimp only
  rw [← h1, ← h2, ← h3, ← inTurn_zip, ← inTurn_zip, ← inTurn_zip]
  delta wideAt dotSize prods dotsOf prodTerms dotTerms dotEntry
  simp only [side, List.map_append, List.map_flatMap, List.map_map, apply_ite (List.map _), List.map_nil, Function.comp_def, one_mul]

/-! ## Counts -/
theorem total_lines (g : Line → ℕ) : total g (lines C v) = ((Slots.order v.t).map fun i => g (line v.P i)).sum := by
  rw [← Slots.map_order]
  simp [total, lines, Slots.weighed, Function.comp_def]
theorem totals_lt (h : OnTest C I u v) (s : ℕ) : total (groupsOf C s) (lines C v) < cap ∧
    total (wholesOf s) (lines C v) + total (joinsOf s) (lines C v) < cap ∧ total (fun K => K.count.val * K.form.products.val.length) (lines C v) < cap := by
  have p0 := h.laws.pack.2.1
  simp only [total_lines, ← List.sum_map_add]
  refine ⟨?_, ?_, ?_⟩ <;> refine lt_of_le_of_lt (List.sum_le_sum fun i _ => ?_) h.test.test.2.1.size <;> rw [mul_add]
  · have := Nat.mul_le_mul_right (line v.P i).form.products.val.length (upto_le (line v.P i).count.val p0)
    unfold groupsOf; split <;> omega
  · unfold wholesOf joinsOf Check.joined; split <;> split <;> omega
  · omega
theorem tail_fold {pack : ℕ} {p : ℕ → Prop} [DecidablePred p] (B : List ℕ) (h : ∀ b ∈ B, 0 < b) (k n : ℕ) : (B.zipIdx k).foldl (fun n b => if p b.2 then
    (upto n.1 b.1, upto n.2 b.1) else (0, pack * upto n.1 b.1 + upto n.2 b.1)) (0, n) = (0, B.foldl upto n) := by
  induction B generalizing k n with
  | nil => rfl
  | cons b B ih => simp [List.zipIdx_cons, upto_zero (h b (by simp)), ih fun c hc => h c (by simp [hc])]
theorem sum_filter_nat {α : Type} (l : List α) (p : α → Bool) (g : α → ℕ) : ((l.filter p).map g).sum = (l.map fun a => if p a then g a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases e : p a <;> simp [e, ih]
theorem staged (h : OnTest C I u v) {s : ℕ} (hs : Slots.lastsIn v.t s ≠ []) {early size kept : ℕ}
    (e1 : early = if total (groupsOf C s) (lines C v) = 0 then 0 else 1 + v.t.split.toNat) (e2 : size = upto (total (groupsOf C s) (lines C v)) 8)
    (e3 : kept = if early = 2 then upto size 8 else size) : Staged C v (total (groupsOf C s) (lines C v))
      (total (wholesOf s) (lines C v) + total (joinsOf s) (lines C v) + 1) early size kept := by
  have ht := h.test.test.2.1
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hs
  obtain ⟨a1, a2⟩ := List.mem_filter.1 ha
  obtain rfl : a.slot.val = s := of_decide_eq_true a2
  have b0 : v.t.blocks.val ≠ [] := fun k => by rw [ht.lasts.2.1 k] at a1; cases a1
  have lv := ht.levels.1
  have small : ∀ i ∈ nats v.t.small.val, ¬ IsWhole (line v.P i).ring ∧ starLanes v.P i = 0 := fun i hi =>
    ⟨(h.laws.narrow _ (ht.small i hi).2.1).1, by rw [starLanes, (h.facts.lines i (ht.small i hi).1).2.2.1]; rfl⟩
  have whole : ∀ i ∈ nats v.t.whole.val, IsWhole (line v.P i).ring ∧ (line v.P i).dot = none := fun i hi =>
    ⟨(ht.whole i hi).2.1 ▸ h.laws.shape.2.2.2.2.2.2.2.1, (ht.whole i hi).2.2.1⟩
  have ends := ht.ends a a1
  have eG : total (groupsOf C a.slot.val) (lines C v) = (((nats v.t.small.val).filter fun i => (line v.P i).slot.elim 0 (·.val) = a.slot.val).map fun i =>
      upto (line v.P i).count.val C.pack * (line v.P i).form.products.val.length).sum := by
    rw [total_lines, Slots.order, List.map_append, List.sum_append, List.sum_eq_zero (l := (nats v.t.whole.val).map _), add_zero, sum_filter_nat]
    · exact congrArg _ (List.map_congr_left fun i hi => by simp [groupsOf, (small i hi).1])
    · intro x hx; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx; simp [groupsOf, (whole i hi).1]
  have eW : total (wholesOf a.slot.val) (lines C v) + total (joinsOf a.slot.val) (lines C v) =
      (((nats v.t.small.val).filter fun i => (line v.P i).slot.elim 0 (·.val) = a.slot.val).map fun i => starLanes v.P i + Check.joined v.P i).sum +
      (((nats v.t.whole.val).filter fun i => (line v.P i).slot.elim 0 (·.val) = a.slot.val).map fun i =>
        (line v.P i).count.val * (line v.P i).form.products.val.length).sum := by
    rw [total_lines, total_lines, ← List.sum_map_add, Slots.order, List.map_append, List.sum_append, sum_filter_nat, sum_filter_nat]
    congr 2
    · exact List.map_congr_left fun i hi => by simp [wholesOf, joinsOf, Check.joined, small i hi]
    · exact List.map_congr_left fun i hi => by simp [wholesOf, joinsOf, whole i hi]
  simp only [Slots.Ends] at ends
  rw [← eG, ← eW] at ends
  have first : 0 < total (groupsOf C a.slot.val) (lines C v) → Slots.blocks v.t 0 = 8 := fun k => ht.counts.2.2.1 b0 (by
    by_contra c
    rw [eG, List.sum_eq_zero] at k
    · omega
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    rw [show (line v.P i).form.products.val = [] from by_contra fun e => c ⟨i, List.mem_of_mem_filter hi, e⟩]; rfl)
  generalize total (groupsOf C a.slot.val) (lines C v) = G at *
  generalize total (wholesOf a.slot.val) (lines C v) + total (joinsOf a.slot.val) (lines C v) + 1 = W at *
  have bl : ∀ l < v.t.levels.val.length, Slots.blocks v.t l ∈ nats v.t.blocks.val := fun l hl => by
    rw [Slots.blocks, getElem!_pos (nats v.t.blocks.val) l (by simpa [← lv])]; exact List.getElem_mem _
  have eB : (nears C v).map List.length = nats v.t.blocks.val := List.ext_getElem (by simp [nears, lv]) fun l h1 h2 => by
    simp [nears, Slots.blocks, List.getElem?_eq_getElem h2]
  have fold : ∀ (f : List (List R) → List (List R)) (g : List ℕ → List ℕ) n, (∀ l, (f l).map List.length = g (l.map List.length)) →
      leftOf (f (nears C v)) n = (g (nats v.t.blocks.val)).foldl upto n := fun f g n k => by rw [← eB, ← k, List.foldl_map]; rfl
  have one : 0 < v.t.blocks.val.length := List.length_pos_iff.2 b0
  have some : early ≤ v.t.levels.val.length ∧ ∀ l < early, Slots.blocks v.t l = 8 := by
    rcases Nat.eq_zero_or_pos G with rfl | k
    · simp [e1]
    rw [if_neg k.ne'] at e1
    cases c : v.t.split <;> simp only [c, Bool.toNat_false, Bool.toNat_true] at e1
    · exact ⟨by omega, fun l hl => by rw [show l = 0 by omega]; exact first k⟩
    · obtain ⟨-, c1, c2⟩ := ht.counts.2.2.2 c
      exact ⟨by omega, fun l hl => by rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl; exacts [first k, c2]⟩
  refine ⟨h.laws.pack.2.1, fun l hl => ht.counts.2.1 _ (bl l hl), e1, some, ⟨e2, e3⟩, ?_⟩
  rw [fold (List.drop early) (List.drop early) _ fun _ => List.map_drop, fold (List.take early) (List.take early) _ fun _ => List.map_take]
  have pos : ∀ b ∈ nats v.t.blocks.val, 0 < b := fun b hb => by have := ht.counts.2.1 b hb; omega
  obtain ⟨s1, s2⟩ := some
  rw [lv, ← nats_length] at s1
  simp only [Slots.blocks] at s2
  generalize nats v.t.blocks.val = B at *
  rcases Nat.eq_zero_or_pos G with rfl | k
  · obtain rfl : early = 0 := e1
    obtain rfl : kept = 0 := by simpa [e2, upto] using e3
    simpa using (Prod.mk.inj ((tail_fold (p := fun k => v.t.split ∧ k = 0) B pos 0 W).symm.trans ends)).2
  rw [if_neg k.ne'] at e1
  cases c : v.t.split <;> simp only [c, Bool.toNat_false, Bool.toNat_true, Nat.reduceAdd] at e1 ends <;> subst e1
  · rcases B with _ | ⟨b, B⟩
    · simp at s1
    obtain rfl : b = 8 := s2 0 (by omega)
    rw [List.zipIdx_cons, List.foldl_cons, if_neg (by simp), tail_fold (p := fun k => false = true ∧ k = 0) B fun b hb => pos b (by simp [hb])] at ends
    simpa [e3, e2] using (Prod.mk.inj ends).2
  · rcases B with _ | ⟨b, _ | ⟨b', B⟩⟩
    · simp at s1
    · simp at s1
    obtain rfl : b = 8 := s2 0 (by omega)
    obtain rfl : b' = 8 := s2 1 (by omega)
    rw [List.zipIdx_cons, List.foldl_cons, if_pos (by simp), List.zipIdx_cons, List.foldl_cons, if_neg (by simp),
      tail_fold (p := fun k => True ∧ k = 0) B fun b hb => pos b (by simp [hb])] at ends
    simpa [e3, e2] using (Prod.mk.inj ends).2

end Refine.SeedEngineFirm.Dispute
