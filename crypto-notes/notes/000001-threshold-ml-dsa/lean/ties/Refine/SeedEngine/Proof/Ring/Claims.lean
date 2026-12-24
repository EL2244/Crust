import Refine.SeedEngine.Proof.Ring.Line
/-! # Lines, their sizes and the claims of the slots -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Polys.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof _root_.SeedEngine
open Finset hiding fold
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check.Proof
open Refine.SeedEngine.Batch.Check (upto blocks Parts Factor blend inSlot)
open Refine.SeedEngine.Batch.Check.Wide
open Refine.Mldsa (Gives read)
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}
variable {w n : ℕ} {val : W → ℕ} {P : Plan} {f : Folds} {s : store.Store}

/-- Line number k of the ring, its first weight, and the line with its weights. -/
def nth (f : Folds) (k : ℕ) : ℕ := (nats f.small.val)[k]!
def first (P : Plan) (f : Folds) (k : ℕ) : ℕ := (((nats f.small.val).take k).map (Check.Wide.takes P)).sum
def pairAt (P : Plan) (f : Folds) (ω : List (Lam n)) (k : ℕ) : Line × List (Lam n) := (line P (nth f k), ω.drop (first P f k))
theorem lines_eq (ω : List (Lam n)) : lines P f ω = (List.range f.small.val.length).map (pairAt P f ω) := rfl
theorem nth_eq {k : ℕ} (h : k < f.small.val.length) : nth f k = (f.small.val[k]).val := by
  rw [nth, getElem!_pos _ k (by simpa using h)]; simp [nats]
theorem nth_mem {k : ℕ} (h : k < f.small.val.length) : nth f k ∈ nats f.small.val := nth_eq h ▸ List.mem_map_of_mem (List.getElem_mem h)
theorem nth_map : (List.range f.small.val.length).map (nth f) = nats f.small.val :=
  List.ext_getElem (by simp) fun k h _ => by
    have h : k < f.small.val.length := by simpa using h
    simp only [List.getElem_map, List.getElem_range, nth_eq h, nats]
theorem first_succ {k : ℕ} (h : k < f.small.val.length) : first P f (k + 1) = first P f k + Check.Wide.takes P (nth f k) := by
  have h' : k < (nats f.small.val).length := by simpa using h
  rw [first, first, List.take_succ_eq_append_getElem h', List.map_append, List.sum_append, nth, getElem!_pos _ k h']; simp
theorem first_le (k : ℕ) : first P f k ≤ Side.weights P f := by
  conv_rhs => rw [Side.weights, ← List.take_append_drop k (nats f.small.val), List.map_append, List.sum_append]
  exact Nat.le_add_right ..
theorem first_end : first P f f.small.val.length = Side.weights P f := by rw [first, ← nats_length, List.take_length, Side.weights]
theorem sum_nth (G : ℕ → ℕ) : ((nats f.small.val).map G).sum = ((List.range f.small.val.length).map fun k => G (nth f k)).sum := by
  rw [← nth_map, List.map_map]; rfl
/-- The lanes of the second wire of a star. -/
def starLanes (P : Plan) (i : ℕ) : ℕ := (line P i).form.star.elim 0 fun a => (node P a.2.val).count.val
theorem small_cell {β : Type} (k : Usize) (h : k.val < f.small.val.length) (hf : RingFit n P f) {g : Line → Result β} {post : β → Prop}
    (hg : g (line P (nth f k.val)) ⦃ post ⦄) : (do
      let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) f.small k
      let l ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Line) P.lines a
      g l) ⦃ post ⦄ := by
  refine spec_bind (vec_at f.small k h) fun a ha => ?_
  have e : a.val = nth f k.val := by rw [nth_eq h, Option.some.inj (ha.symm.trans (at_get h))]
  rw [alloc.vec.Vec.index_slice_index]
  exact spec_bind (Batch.Proof.line_at a (e ▸ (hf.lines _ (nth_mem h)).1)) fun l el => by rw [el, e]; exact hg

section Sizes
variable (hf : RingFit n P f)
include hf
theorem sizes : Side.weights P f < 2 ^ 32 ∧ groups P f < 2 ^ 32 ∧ f.small.val.length < 2 ^ 32 ∧ ((nats f.small.val).map (starLanes P)).sum < 2 ^ 32 := by
  have t : ∀ i, Check.Wide.takes P i ≤ (line P i).count.val := fun i => upto_le _ (by norm_num)
  refine ⟨lt_of_le_of_lt (List.sum_le_sum fun i _ => ?_) hf.size.1, lt_of_le_of_lt (List.sum_le_sum fun i _ => ?_) hf.size.1,
    lt_of_le_of_lt ?_ hf.size.1, lt_of_le_of_lt (List.sum_le_sum fun i hi => ?_) hf.size.1⟩
  · have := t i; rw [Nat.mul_succ]; omega
  · have := Nat.mul_le_mul_right (line P i).form.products.val.length (t i); rw [Nat.mul_succ]; omega
  · rw [← nats_length, ← List.length_map]
    refine List.length_le_sum_of_one_le _ fun a ha => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    have := (hf.lines i hi).2.2.1
    rw [Nat.mul_succ]; omega
  · exact Nat.le_add_left ..
theorem line_sizes {i : ℕ} (hi : i ∈ nats f.small.val) : (line P i).count.val < 2 ^ 32 ∧ (line P i).form.products.val.length < 2 ^ 32 ∧
    ∀ a ∈ (line P i).form.star, (node P a.1.val).count.val < 2 ^ 32 := by
  have := lt_of_le_of_lt (List.le_sum_of_mem (List.mem_map_of_mem hi)) hf.size.1
  have c0 := (hf.lines i hi).2.2.1
  have := Nat.mul_le_mul_right (line P i).form.products.val.length c0
  rw [cap, Nat.mul_succ] at *
  refine ⟨by omega, by omega, fun a ha => ?_⟩
  obtain ⟨G, p, p0, -, ca, -⟩ := (hf.lines i hi).2.2.2.2.2.2.2 a ha
  exact ca.2.2 ▸ p0.2
end Sizes

theorem lefts_len (x : ℕ → List (Lam n)) (l : Line × List (Lam n)) :
    (lefts x l).length = 256 * upto l.1.count.val 256 * l.1.form.products.val.length := by simp [lefts, List.length_flatMap, Nat.mul_comm]
theorem rights_len (x : ℕ → List (Lam n)) (l : Line × List (Lam n)) :
    (rights x l).length = 256 * upto l.1.count.val 256 * l.1.form.products.val.length := by simp [rights, List.length_flatMap, Nat.mul_comm]
theorem star_len (x : ℕ → List (Lam n)) (l : Line × List (Lam n)) : (starLefts x l).length = (starRights x l).length := by
  simp [starLefts, starRights, List.length_flatMap]
theorem dot_products {x : ℕ → List (Lam n)} {l : Line × List (Lam n)} (h : ∀ p ∈ l.1.form.products.val, (x p.1.val).length ≤ l.1.count.val) :
    dot (lefts x l) (rights x l) = ∑ i ∈ range l.1.count.val, rowWeight l i * productsAt x l.1 i := by
  rw [lefts, rights, dot_flatMap _ _ _ (by simp), List.map_congr_left (g := fun p => ∑ i ∈ range l.1.count.val,
    rowWeight l i * ((x p.1.val).getD i 0 * (x p.2.val).getD i 0)) fun p hp => ?_, sum_swap]
  · rfl
  · rw [Ring.dot_range, ← sum_subset (range_mono (le_mul_upto l.1.count.val (b := 256) (by norm_num)))]
    · exact sum_congr rfl fun i _ => mul_assoc ..
    · intro i _ hi
      rw [getD_past ((h p hp).trans (by simpa using hi)), mul_zero, zero_mul]
theorem dot_star {x : ℕ → List (Lam n)} {l : Line × List (Lam n)} (h : ∀ a ∈ l.1.form.star, 256 ∣ (x a.2.val).length) :
    dot (starLefts x l) (starRights x l) = ∑ i ∈ range l.1.count.val, rowWeight l i * starRow x l.1 i := by
  unfold starLefts starRights starRow
  cases e : l.1.form.star with
  | none => simp [dot]
  | some a =>
    obtain ⟨p, ep⟩ := h a e
    simp only [Option.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil, Option.elim]
    rw [dot_getD _ _ (n := p * 256) (by simp [ep, Nat.mul_comm]), SeedEngine.Proof.Check.sum_blocks]
    simp only [ep, Nat.mul_div_cancel_left _ (show 0 < 256 by norm_num), starAt, mul_sum]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b hb => ?_
    have := mem_range.1 hj; have := mem_range.1 hb
    rw [getD_range_map, if_pos (by omega), sum_mul, show (j * 256 + b) % 256 = b by omega, show (j * 256 + b) / 256 = j by omega,
      show j * 256 + b = 256 * j + b by omega]
    exact sum_congr rfl fun i _ => by ring
theorem row_linear (x : Seen (Lam n)) (l : Line × List (Lam n)) : rowSum x false l = ∑ i ∈ range l.1.count.val, rowWeight l i * plain x l.1 i := by
  simp [rowSum]
/-- What the sums of a slot hold at the end. -/
def inAll (P : Plan) (f : Folds) (x : Seen (Lam n)) (ω : List (Lam n)) (all : Bool) (a : ℕ) : Lam n :=
  ((lines P f ω).map fun l => if slotOf l.1 = a then rowSum x all l else 0).sum
/-- The cell that a line adds to, and what the cells hold at the end. -/
def spot (f : Folds) (L : Line) : ℕ := if f.alone then 0 else slotOf L
def inAt (P : Plan) (f : Folds) (x : Seen (Lam n)) (ω : List (Lam n)) (all : Bool) (a : ℕ) : Lam n :=
  ((lines P f ω).map fun l => if spot f l.1 = a then rowSum x all l else 0).sum
theorem inAt_eq (ha : f.alone = false) (x : Seen (Lam n)) (ω : List (Lam n)) (all : Bool) (a : ℕ) : inAt P f x ω all a = inAll P f x ω all a := by
  simp only [inAt, inAll, spot, ha, Bool.false_eq_true, if_false]
theorem claim_z (x : Seen (Lam n)) (ω : List (Lam n)) (a : ℕ) (now : ℕ → List (Lam n)) : (claimIn P f x ω a now).z = -inAll P f x ω false a := by
  simp only [claimIn, sum_filter', inSlot_iff, inAll, row_linear]
theorem claim_error (x : Seen (Lam n)) (ω : List (Lam n)) (a : ℕ)
    (h : ∀ l ∈ lines P f ω, (∀ p ∈ l.1.form.products.val, (x.points p.1.val).length ≤ l.1.count.val) ∧
      ∀ a ∈ l.1.form.star, 256 ∣ (x.points a.2.val).length) :
    (claimIn P f x ω a x.points).error (checkL n) = inAll P f x ω true a := by
  rw [error_eq, claim_z]
  · have z : dot (f.last.toList.map fun a => (x.points a.1.val).getD 0 0) (f.last.toList.map fun _ => (0 : Lam n)) = 0 := by
      cases f.last <;> simp [dot]
    simp only [claimIn]
    rw [dot_append (by simp only [List.length_flatMap, star_len]), z, add_zero, dot_flatMap _ _ _ fun l => by rw [lefts_len, rights_len],
      dot_flatMap _ _ _ (star_len _), sum_filter', sum_filter', inAll, inAll,
      sub_neg_eq_add, ← List.sum_map_add, ← List.sum_map_add]
    refine congrArg _ (List.map_congr_left fun l hl => ?_)
    simp only [inSlot_iff]
    split
    · rw [dot_products (h l hl).1, dot_star (h l hl).2, rowSum, rowSum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by simp only [if_true, Bool.false_eq_true, if_false]; ring
    · simp
  · simp only [claimIn, List.length_flatMap]
    refine List.dvd_sum fun k hk => ?_
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hk
    rw [lefts_len, Nat.mul_assoc]
    exact Nat.dvd_mul_right ..

/-- The words ws hold the weights ω with the factors of their lines. -/
def Weighed (P : Plan) (f : Folds) (g : ℕ → Lam n) (ω : List (Lam n)) : Prop := ∀ k < f.small.val.length, ∀ j < Check.Wide.takes P (nth f k),
  g (first P f k + j) = ω.getD (first P f k + j) 0 * 2 ^ (n - low (line P (nth f k)).ring)
/-- The entries of all lines. -/
def allEntries (P : Plan) (f : Folds) (k : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range k).flatMap fun k => entriesOf (line P (nth f k)) (Check.Wide.takes P (nth f k)) (first P f k)
theorem allEntries_length (k : ℕ) : (allEntries P f k).length =
    ((List.range k).map fun k => Check.Wide.takes P (nth f k) * (line P (nth f k)).form.products.val.length).sum := by
  simp only [allEntries, List.length_flatMap, entriesOf_length]
theorem lanes_eq {c : check.ring.Side W} {ω : List (Lam n)} (he : c.entries.val.map view = allEntries P f f.small.val.length)
    (hw : Weighed P f (rd (inL n val) c.weights.val) ω) (now : ℕ → List (Lam n)) :
    leftLanes n val c now = (lines P f ω).flatMap (lefts now) ∧ rightLanes n c now = (lines P f ω).flatMap (rights now) := by
  have a : leftLanes n val c now = (c.entries.val.map view).flatMap fun e => (List.range 256).map fun a =>
      rd (inL n val) c.weights.val e.2.2.2 * genL n ^ a * (now e.1).getD (256 * e.2.2.1 + a) 0 := by
    rw [List.flatMap_map, leftLanes, elW_eq]; simp only [rd_getD]; rfl
  have b : rightLanes n c now = (c.entries.val.map view).flatMap fun e => (List.range 256).map fun a =>
      (now e.2.1).getD (256 * e.2.2.1 + a) 0 := by rw [List.flatMap_map]; rfl
  rw [a, b, he, allEntries, lines_eq, List.flatMap_assoc, List.flatMap_assoc, List.flatMap_map, List.flatMap_map]
  constructor <;> refine List.flatMap_congr fun k hk => ?_ <;>
    simp only [lefts, rights, pairAt, entriesOf, List.flatMap_assoc, List.flatMap_map, Check.Wide.takes, range_mul, rowWeight]
  refine List.flatMap_congr fun p _ => List.flatMap_congr fun g hg => List.map_congr_left fun a ha => ?_
  have ha := List.mem_range.1 ha
  rw [hw k (List.mem_range.1 hk) g (List.mem_range.1 hg), show (256 * g + a) % 256 = a by omega, show (256 * g + a) / 256 = g by omega, getD_drop]
theorem entries_ok (hf : RingFit n P f) {e : check.Entry} (h : view e ∈ allEntries P f f.small.val.length) :
    Factor P f e.left.val ∧ Factor P f e.right.val ∧ 256 * e.group.val < (node P e.left.val).count.val ∧
      256 * e.group.val < (node P e.right.val).count.val ∧ e.weight.val < Side.weights P f := by
  obtain ⟨k, hk, h⟩ := List.mem_flatMap.1 h
  obtain ⟨p, hp, h⟩ := List.mem_flatMap.1 h
  obtain ⟨g, hg, h⟩ := List.mem_map.1 h
  have hk := List.mem_range.1 hk
  have hg := List.mem_range.1 hg
  simp only [view, Prod.mk.injEq] at h
  obtain ⟨e1, e2, e3, e4⟩ := h
  have s1 := first_succ (P := P) hk
  have s2 := first_le (P := P) (f := f) (k + 1)
  obtain ⟨-, -, -, -, fw, -⟩ := hf.lines _ (nth_mem hk)
  have := mul_upto_lt (line P (nth f k)).count.val (b := 256) (by norm_num)
  rw [← e1, ← e2, ← e3, ← e4, (fw _ (mem_wires hp).1).2.2, (fw _ (mem_wires hp).2).2.2]
  unfold Check.Wide.takes at hg s1
  exact ⟨⟨_, nth_mem hk, p, hp, .inl rfl⟩, ⟨_, nth_mem hk, p, hp, .inr rfl⟩, by omega, by omega, by omega⟩

end Refine.SeedEngine.Polys.Ring
