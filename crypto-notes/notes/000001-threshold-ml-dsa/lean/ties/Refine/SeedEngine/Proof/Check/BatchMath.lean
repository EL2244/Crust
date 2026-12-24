import Refine.SeedEngine.Proof.Check.BatchSmall
import Refine.SeedEngine.Proof.Check.BatchDots
/-! # Entries and sums are the claims of the slots -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Checks R} {good : T → Prop} {el : T → R} {al : Bool}
variable {P : Plan} {f : Folds} {x : Mem} {w : List R}

theorem range_mul {α : Type} (c n : ℕ) (H : ℕ → α) :
    (List.range (c * n)).map H = (List.range n).flatMap fun g => (List.range c).map fun b => H (c * g + b) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, List.range_add, List.map_append, ih, List.range_succ, List.flatMap_append]; simp
theorem sum_range_le (G : ℕ → ℕ) {k n : ℕ} (h : k ≤ n) : ((List.range k).map G).sum ≤ ((List.range n).map G).sum := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add, List.map_append, List.sum_append]; omega
theorem dot_flatMap {α : Type} (l : List α) (F G : α → List R) (h : ∀ a, (F a).length = (G a).length) :
    dot (l.flatMap F) (l.flatMap G) = (l.map fun a => dot (F a) (G a)).sum := by
  induction l with
  | nil => simp [dot]
  | cons a l ih => rw [List.flatMap_cons, List.flatMap_cons, dot_append (h a), ih, List.map_cons, List.sum_cons]
theorem dot_range (n : ℕ) (F G : ℕ → R) : dot ((List.range n).map F) ((List.range n).map G) = ∑ i ∈ range n, F i * G i := by
  rw [dot_getD _ _ (n := n) (by simp)]
  exact sum_congr rfl fun i hi => by rw [getD_range_map, getD_range_map, if_pos (mem_range.1 hi), if_pos (mem_range.1 hi)]
theorem sum_filter' {α : Type} (l : List α) (p : α → Bool) (G : α → R) :
    ((l.filter p).map G).sum = (l.map fun a => if p a then G a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem small_map : (List.range f.small.val.length).map (fun k => (order f)[k]!) = nats f.small.val :=
  List.ext_getElem (by simp) fun k h _ => by
    have h : k < f.small.val.length := by simpa using h
    simp only [List.getElem_map, List.getElem_range, order_small h, nats]
theorem whole_map : (List.range f.whole.val.length).map (fun k => (order f)[f.small.val.length + k]!) = nats f.whole.val :=
  List.ext_getElem (by simp) fun k h _ => by
    have h : k < f.whole.val.length := by simpa using h
    simp only [List.getElem_map, List.getElem_range, order_whole h, nats]
/-- The groups or whole products of line i. -/
def cost (C : Checks R) (P : Plan) (i : ℕ) : ℕ := takes C P i * (line P i).form.products.val.length
theorem products_eq : smallProducts C P f = ((List.range f.small.val.length).map fun k => cost C P (order f)[k]!).sum := by
  rw [smallProducts, ← small_map, List.map_map]; rfl
theorem groups_eq (hg : C.small ≠ .Large) : groups C P f = ((List.range f.small.val.length).map fun k => cost C P (order f)[k]!).sum := by
  rw [groups, if_neg hg, products_eq]
/-- The whole products from the stars of the first k small lines. -/
def starsTo (P : Plan) (f : Folds) (k : ℕ) : ℕ := ((List.range k).map fun k => starLanes P (order f)[k]!).sum
theorem starsTo_succ (k : ℕ) : starsTo P f (k + 1) = starsTo P f k + starLanes P (order f)[k]! := by
  rw [starsTo, List.range_succ, List.map_append, List.sum_append]; simp [starsTo]
/-- The whole products from the dots of the first k small lines. -/
def dotsTo (P : Plan) (f : Folds) (k : ℕ) : ℕ := ((List.range k).map fun k => joined P (order f)[k]!).sum
theorem dotsTo_succ (k : ℕ) : dotsTo P f (k + 1) = dotsTo P f k + joined P (order f)[k]! := by
  rw [dotsTo, List.range_succ, List.map_append, List.sum_append]; simp [dotsTo]
theorem singles_eq (hg : C.small ≠ .Large) : singles C P f = ((List.range f.whole.val.length).map fun k => cost C P (order f)[f.small.val.length + k]!).sum +
    starsTo P f f.small.val.length + dotsTo P f f.small.val.length := by
  rw [singles, if_neg hg, ← whole_map, ← small_map, List.map_map, List.map_map, List.map_map]; rfl
theorem costs_lt (hf : All.FitsAs C P f al) (h : 0 < C.pack) : groups C P f + singles C P f < cap := by
  refine lt_of_le_of_lt ?_ hf.size
  have part : ∀ g : ℕ → ℕ, ((nats f.small.val).map g).sum ≤ ((order f).map g).sum := fun g => by
    rw [order, List.map_append, List.sum_append]; exact Nat.le_add_right ..
  have e : groups C P f + singles C P f = smallProducts C P f + (((nats f.whole.val).map fun i =>
      takes C P i * (line P i).form.products.val.length).sum + ((nats f.small.val).map (starLanes P)).sum + ((nats f.small.val).map (joined P)).sum) := by
    rw [groups, singles]; split <;> omega
  rw [e, smallProducts, ← Nat.add_assoc, ← Nat.add_assoc, ← List.sum_append, ← List.map_append, List.sum_map_add, List.sum_map_add]
  exact Nat.add_le_add (Nat.add_le_add (sum_le_sum' _ fun i m => Nat.mul_le_mul (takes_le (hf.lines i m) h) (Nat.le_succ _)) (part _)) (part _)
theorem count_lt (hf : All.FitsAs C P f al) {i : ℕ} (h : i ∈ order f) : (line P i).count.val < cap := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun i => (line P i).count.val * ((line P i).form.products.val.length + 1) +
    starLanes P i + joined P i) h)
  have := hf.size
  have := Nat.le_mul_of_pos_right (line P i).count.val (show 0 < (line P i).form.products.val.length + 1 by omega)
  omega
theorem wholes_eq : wholes C P f w = (List.range f.whole.val.length).map fun k => weighed C P f w (f.small.val.length + k) := by
  rw [wholes, List.range'_eq_map_range, List.map_map]; rfl

theorem cost_small (hf : All.FitsAs C P f al) {k : ℕ} (hk : k < f.small.val.length) : cost C P (order f)[k]! =
    upto (line P (order f)[k]!).count.val C.pack * (line P (order f)[k]!).form.products.val.length := by
  rw [cost, takes]
  cases c : (line P (order f)[k]!).dot with
  | none => rw [Option.elim_none, if_pos (small_in hf hk).2]
  | some d => rw [((hf.lines _ (order_mem (by rw [order_length]; omega))).1 d c).2.alone.1]; rfl
/-- The entries of the first n small lines. -/
def entriesTo (C : Checks R) (P : Plan) (f : Folds) (n : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range n).flatMap fun k => entriesOf (line P (order f)[k]!) (upto (line P (order f)[k]!).count.val C.pack) (start C P f k)
theorem entriesTo_length (hf : All.FitsAs C P f al) {n : ℕ} (h : n ≤ f.small.val.length) :
    (entriesTo C P f n).length = ((List.range n).map fun k => cost C P (order f)[k]!).sum := by
  simp only [entriesTo, List.length_flatMap, entriesOf_length]
  exact congrArg _ (List.map_congr_left fun k hk => (cost_small hf ((List.mem_range.1 hk).trans_le h)).symm)
theorem lanes_eq (hf : All.FitsAs C P f al) (p0 : 0 < C.pack) {g : check.Groups T} (he : g.entries.val.map view = entriesTo C P f f.small.val.length)
    (hw : g.weights.val.map el = w) (now : ℕ → Vec) : leftLanes C el g now = (smalls C P f w).flatMap (lefts C now) ∧
      rightLanes C g now = (smalls C P f w).flatMap (rights C now) := by
  have a : leftLanes C el g now = (g.entries.val.map view).flatMap fun e => (List.range C.pack).map fun a =>
      w.getD e.2.2.2 0 * C.basis ^ a * (C.lanes (now e.1)).getD (C.pack * e.2.2.1 + a) 0 := by rw [List.flatMap_map, ← hw]; rfl
  have b : rightLanes C g now = (g.entries.val.map view).flatMap fun e => (List.range C.pack).map fun a =>
      (C.lanes (now e.2.1)).getD (C.pack * e.2.2.1 + a) 0 := by rw [List.flatMap_map]; rfl
  rw [a, b, he, entriesTo, smalls, List.flatMap_assoc, List.flatMap_assoc, List.flatMap_map, List.flatMap_map]
  constructor <;> refine List.flatMap_congr fun k hk => ?_ <;> have r := (small_in hf (List.mem_range.1 hk)).2 <;>
    simp only [lefts, rights, weighed, entriesOf, List.flatMap_assoc, List.flatMap_map, width, r, if_true, range_mul, rowWeight, entry]
  refine List.flatMap_congr fun p _ => List.flatMap_congr fun c _ => List.map_congr_left fun a ha => ?_
  have ha := List.mem_range.1 ha
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha, Nat.mul_add_div p0, Nat.div_eq_of_lt ha, getD_drop]; rfl


theorem lefts_length (now : ℕ → Vec) (l : Line × List R) : (lefts C now l).length = width C l.1 * l.1.form.products.val.length := by
  simp [lefts, List.length_flatMap, Nat.mul_comm]
theorem rights_length (now : ℕ → Vec) (l : Line × List R) : (rights C now l).length = width C l.1 * l.1.form.products.val.length := by
  simp [rights, List.length_flatMap, Nat.mul_comm]
theorem stars_length (now : ℕ → Vec) (l : Line × List R) : (starLefts C now l).length = (starRights C now l).length := by
  unfold starLefts starRights; cases l.1.form.star <;> simp
theorem linear_small {l : Line × List R} (h : l.1.slot ≠ none) (s : ℕ) :
    linearIn C x s l = if slotOf l.1 = s then rowSum C x false l else 0 := by
  obtain ⟨a, e⟩ := Option.ne_none_iff_exists'.1 h
  simp [linearIn, slotOf, e, rowSum]
theorem sum_swap {α : Type} (l : List α) (n : ℕ) (a : ℕ → R) (G : α → ℕ → R) :
    (l.map fun p => ∑ i ∈ range n, a i * G p i).sum = ∑ i ∈ range n, a i * (l.map fun p => G p i).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp [ih, mul_add, sum_add_distrib]
theorem dot_small (p0 : 0 < C.pack) {l : Line × List R} (r : l.1.ring = C.small)
    (h : ∀ p ∈ l.1.form.products.val, (C.lanes (x.points p.1.val)).length ≤ l.1.count.val) :
    dot (lefts C x.points l) (rights C x.points l) + rowSum C x false l = rowSum C x true l := by
  rw [lefts, rights, dot_flatMap _ _ _ (by simp), List.map_congr_left (g := fun p => ∑ i ∈ range l.1.count.val,
    rowWeight C l i * (entry C l.1 (x.points p.1.val) i * entry C l.1 (x.points p.2.val) i)) fun p hp => ?_, sum_swap, rowSum, rowSum,
    ← sum_add_distrib]
  · exact sum_congr rfl fun i _ => by simp only [productsAt, if_true, Bool.false_eq_true, if_false]; ring
  · rw [dot_range, ← sum_subset (range_mono (show l.1.count.val ≤ width C l.1 by rw [width, if_pos r]; exact le_mul_upto _ p0))]
    · exact sum_congr rfl fun i _ => mul_assoc ..
    · intro i _ hi
      rw [entry, if_pos r, getD_past ((h p hp).trans (by simpa using hi)), mul_zero, zero_mul]
theorem inSlot_iff (s : ℕ) (l : Line × List R) : inSlot s l = true ↔ slotOf l.1 = s := by simp [inSlot, slotOf]

theorem small_linear {l : Line × List R} (h : l.1.slot ≠ none) (s : ℕ) : smallIn C P x s l =
    ((if slotOf l.1 = s then own C x true l else 0) + partsIn C P x s l) + if slotOf l.1 = s then dotPlain C x l else 0 := by
  unfold smallIn own dotPlain
  cases c : l.1.dot with
  | none => simp [linear_small h, add_comm]
  | some d => simp [inSlot_iff]
/-- What cell s of the sums holds before the dots that wait. -/
def summed (C : Checks R) (P : Plan) (f : Folds) (x : Mem) (w : List R) (folded : Bool) (s : ℕ) : R :=
  ((smalls C P f w).map fun l => (if slotOf l.1 = s then own C x folded l else 0) + partsIn C P x s l).sum +
    ((wholes C P f w).map (linearIn C x s)).sum
theorem claim_z (h : ∀ l ∈ smalls C P f w, l.1.slot ≠ none ∧ slotOf l.1 = 0) (now : ℕ → Vec) :
    (claimIn C P f x w 0 now).z = -(summed C P f x w true 0 + ((smalls C P f w).map (dotPlain C x)).sum) := by
  simp only [claimIn, summed, List.sum_append]
  rw [List.map_congr_left fun l hl => small_linear (h l hl).1 0, List.sum_map_add,
    List.map_congr_left (g := dotPlain C x) fun l hl => if_pos (h l hl).2]
  ring
theorem claim_error (p0 : 0 < C.pack) (h : ∀ l ∈ smalls C P f w, l.1.slot ≠ none ∧ l.1.ring = C.small ∧
      (∀ p ∈ l.1.form.products.val, (C.lanes (x.points p.1.val)).length ≤ l.1.count.val) ∧ (l.1.dot ≠ none → l.1.form.products.val = [])) (s : ℕ) :
    let small := (smalls C P f w).filter (inSlot s)
    let whole := (wholes C P f w).filter (inSlot s)
    (claimIn C P f x w s x.points).error C =
      dot (small.flatMap (starLefts C x.points) ++ whole.flatMap (lefts C x.points)) (small.flatMap (starRights C x.points) ++
        whole.flatMap (rights C x.points)) + summed C P f x w false s := by
  intro small whole
  have z : ∀ (l : List (Wire × Place)) (g : Wire × Place → R), dot (l.map g) (l.map fun _ => 0) = 0 := fun l g => by
    rw [dot_getD _ _ le_rfl]
    refine sum_eq_zero fun k _ => ?_
    rw [show (l.map fun _ => (0 : R)).getD k 0 = 0 by rw [List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[k]? <;> rfl, mul_zero]
  have dl : ∀ l, (dotLefts C x.points l).length = (dotRights C x.points l).length := fun l => by simp only [dot_lengths]
  have e : ((smalls C P f w).map fun l => if inSlot s l then dot (lefts C x.points l) (rights C x.points l) else 0).sum +
      ((smalls C P f w).map fun l => if inSlot s l then dot (dotLefts C x.points l) (dotRights C x.points l) else 0).sum +
      ((smalls C P f w).map (smallIn C P x s)).sum =
      ((smalls C P f w).map fun l => (if slotOf l.1 = s then own C x false l else 0) + partsIn C P x s l).sum := by
    rw [← List.sum_map_add, ← List.sum_map_add]
    refine congrArg _ (List.map_congr_left fun l hl => ?_)
    obtain ⟨h1, h2, h3, h4⟩ := h l hl
    simp only [inSlot_iff, small_linear h1, own, dotPlain]
    split
    · by_cases c : l.1.dot = none
      · rw [if_pos c, if_pos c, Bool.not_true, Bool.not_false, ← dot_small p0 h2 h3]; simp [dotLefts, c, dot]; ring
      · rw [if_neg c, if_neg c]; simp [lefts, h4 c, dot]; ring
    · simp
  rw [error_eq]
  · simp only [claimIn, List.sum_append, ← List.append_assoc]
    rw [dot_append (by simp only [List.length_append, List.length_flatMap, stars_length, lefts_length, rights_length, dl]), z, add_zero,
      dot_append (by simp only [List.length_append, List.length_flatMap, stars_length, lefts_length, rights_length]),
      dot_flatMap _ _ _ (fun l => by rw [lefts_length, rights_length]), dot_flatMap _ _ _ dl, sum_filter', sum_filter', summed, ← e]
    ring
  · simp only [claimIn, List.length_flatMap]
    refine List.dvd_sum fun n hn => ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hn
    rw [lefts_length, width, if_pos (h l (List.mem_of_mem_filter hl)).2.1, Nat.mul_assoc]
    exact Nat.dvd_mul_right ..

end Refine.SeedEngine.Batch.Check.Proof
