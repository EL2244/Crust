import Refine.SeedEngineFirm.Proof.Honest.Track.Levels
/-! # The form of the claims after the levels -/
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
open Slots (smalls wholes claim blocks lastsIn Multiplies)
variable {v : Mem} {τ : Claims R} {l s : ℕ} {w : List R}

/-- The claim has so many groups and other entries, and what a level makes of these numbers. -/
def Shape (C : Field R T) (p : Check.Parts R) (n : ℕ × ℕ) : Prop := p.xs.length = C.pack * n.1 ∧ p.xw.length = n.2
def turn (C : Field R T) (t : Test) (n b : ℕ × ℕ) : ℕ × ℕ :=
  if t.split ∧ b.2 = 0 then (upto n.1 b.1, upto n.2 b.1) else (0, C.pack * upto n.1 b.1 + upto n.2 b.1)
theorem Shape.next (p0 : 0 < C.pack) {p n} (h : Shape C p n) (b : ℕ) (kept : List R) (z : R) :
    Shape C (p.next C.toChecks b (t.split && l == 0) kept z) (turn C t n (b, l)) := by
  unfold turn
  split
  · next k => simp [Shape, k.1, show l = 0 from k.2, next_apart, Check.Parts.near, Check.Parts.far, h.1, h.2, Nat.mul_div_cancel_left _ p0]
  · next k =>
    rw [show (t.split && l == 0) = false by simpa using k]
    simp [Shape, next_joined, Check.Parts.near, Check.Parts.far, h.1, h.2, Nat.mul_div_cancel_left _ p0]
theorem Levelled.shape (p0 : 0 < C.pack) (hs : s < P.terms.slots.val) {n} (h0 : ∀ w, Shape C (claim C P t v w false s v.points) n)
    (h : Levelled C P t v t.blocks.val.length τ) : Shape C (inSlot τ s v.points) ((nats t.blocks.val).zipIdx.foldl (turn C t) n) := by
  have len := nats_length t.blocks.val
  have := Levelled.keeps (I := fun l p => l ≤ t.blocks.val.length → Shape C p (((nats t.blocks.val).zipIdx.take l).foldl (turn C t) n)) hs
    (fun w _ => h0 w) (fun l p kept z k hl => by
      rw [List.take_succ_eq_append_getElem (by simpa using hl), List.foldl_append, List.getElem_zipIdx, Nat.zero_add,
        ← getElem!_pos (nats t.blocks.val) l (by omega)]
      exact (k (by omega)).next p0 ..) h le_rfl
  rwa [List.take_of_length_le (by simp)] at this
theorem sum_here {A : List (Line × List R)} {B : List ℕ} (e : A.map (·.1) = B.map (line P)) (f : Line → ℕ) :
    ((A.filter (Check.inSlot s)).map (f ·.1)).sum = ((B.filter fun i => (line P i).slot.elim 0 (·.val) = s).map fun i => f (line P i)).sum := by
  have := congrArg (fun X => ((X.filter fun K : Line => K.slot.elim 0 (·.val) == s).map f).sum) e
  simp only [List.filter_map, List.map_map] at this
  exact this
theorem lines_small : (smalls C P t w).map (·.1) = (nats t.small.val).map (line P) := List.ext_getElem (by simp [Slots.smalls]) fun k h _ => by
  have h : k < t.small.val.length := by simpa [Slots.smalls] using h
  simp [Slots.smalls, Slots.weighed, Slots.order_small h, nats]
theorem lines_whole : (wholes C P t w).map (·.1) = (nats t.whole.val).map (line P) := List.ext_getElem (by simp [Slots.wholes]) fun k h _ => by
  have h : k < t.whole.val.length := by simpa [Slots.wholes] using h
  simp [Slots.wholes, Slots.weighed, Slots.order_whole h, nats]
theorem lasts_one (ht : TestOk C P t) {a} (ha : a ∈ t.lasts.val) : lastsIn t a.slot.val = [a] := by
  have k := List.pairwise_map.1 ht.lasts.1
  unfold lastsIn
  generalize t.lasts.val = A at ha k
  induction A with
  | nil => cases ha
  | cons b A ih =>
    obtain ⟨k1, k2⟩ := List.pairwise_cons.1 k
    rcases List.mem_cons.1 ha with rfl | m
    · rw [List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.2 fun c hc => by simpa using (k1 c hc).ne']
    · rw [List.filter_cons_of_neg (by simpa using (k1 a m).ne), ih m k2]

section
variable (L : Sited C pt slot P) (ht : TestOk C P t) (h : Levelled C P t v t.blocks.val.length τ)
include L ht h
/-- A slot with a place of Open ends on one entry. -/
theorem ends_one (st : ∀ i ∈ nats t.small.val, ∀ a ∈ (line P i).form.star, (C.lanes (v.points a.2.val)).length = (node P a.2.val).count.val)
    {a} (ha : a ∈ t.lasts.val) : Shape C (inSlot τ a.slot.val v.points) (0, 1) := by
  have h0 : t.blocks.val ≠ [] := fun e => by simp [ht.lasts.2.1 e] at ha
  rw [← ht.ends a ha]
  refine Levelled.shape L.pack (ht.lasts.2.2.2 a ha).1 (fun w => ⟨?_, ?_⟩) h <;>
    simp only [claim, h0, false_and, if_false, List.length_append, List.length_flatMap, lefts_length, List.length_map, lasts_one ht ha]
  · rw [← sum_here (lines_small (C := C) (w := w)) fun K => upto K.count.val C.pack * K.form.products.val.length, ← List.sum_map_mul_left]
    exact congrArg _ (List.map_congr_left fun l _ => by rw [width, if_pos (show l.1.ring = (C.on l.1).small from rfl), Nat.mul_assoc]; rfl)
  · simp only [starLanes, Check.joined]
    rw [← sum_here (lines_whole (C := C) (w := w)) fun K => K.count.val * K.form.products.val.length, ← sum_here (lines_small (C := C) (w := w))
      fun K => K.form.star.elim 0 (fun a => (node P a.2.val).count.val) + K.dot.elim 0 fun d => d.inner.val * d.outer.val, List.sum_map_add,
      List.map_congr_left (f := fun l => (Slots.starLefts C v.points l).length)
        (g := fun l => l.1.form.star.elim 0 fun a => (node P a.2.val).count.val) fun l hl => ?_,
      List.map_congr_left (f := fun l : Line × List R => width C.toChecks l.1 * l.1.form.products.val.length)
        (g := fun l => l.1.count.val * l.1.form.products.val.length) fun l hl => ?_]
    · simp only [dot_lengths, List.length_singleton]; omega
    · obtain ⟨i, -, -, -, r, -⟩ := whole_facts L ht (List.mem_filter.1 hl).1
      rw [width, if_neg (r ▸ L.ne.symm)]
    · obtain ⟨i, mi, e, -⟩ := small_facts L ht (List.mem_filter.1 hl).1
      unfold Slots.starLefts
      cases c : l.1.form.star with
      | none => rfl
      | some b => simpa using st i mi b (e ▸ c)
/-- A slot in which nothing multiplies has no entries. -/
theorem bare (hs : s < P.terms.slots.val) (hm : ∀ i ∈ Slots.order t, (line P i).slot.elim 0 (·.val) = s → ¬ Multiplies (line P i))
    (hl : lastsIn t s = []) : (inSlot τ s v.points).xs = [] ∧ (inSlot τ s v.points).xw = [] := by
  refine Levelled.keeps (I := fun _ p => p.xs = [] ∧ p.xw = []) hs (fun w => ?_) (fun l p kept z k => ?_) h
  · have small (l) (m : l ∈ (smalls C P t w).filter (Check.inSlot s)) : l.1.dot = none ∧ l.1.form.products.val = [] ∧ l.1.form.star = none := by
      obtain ⟨i, -, e, mi, -⟩ := small_facts L ht (List.mem_filter.1 m).1
      simpa [Slots.Multiplies, ← e] using hm i mi (e ▸ beq_iff_eq.1 (List.mem_filter.1 m).2)
    have whole (l) (m : l ∈ (wholes C P t w).filter (Check.inSlot s)) : l.1.form.products.val = [] := by
      obtain ⟨i, -, e, mi, -⟩ := whole_facts L ht (List.mem_filter.1 m).1
      by_contra c
      exact hm i mi (e ▸ beq_iff_eq.1 (List.mem_filter.1 m).2) (.inr (.inl (e ▸ c)))
    simp only [claim, hl, List.map_nil, List.append_eq_nil_iff, List.flatMap_eq_nil_iff, and_true]
    refine ⟨fun l m => ?_, fun l m => ?_, fun l m => by simp [lefts, whole l m], fun l m => by simp [dotLefts, small l m]⟩ <;> split at m
    · cases m
    · simp [lefts, small l m]
    · cases m
    · simp [Slots.starLefts, small l m]
  · have z (b : ℕ) : upto 0 b = 0 := by unfold upto; rcases b with _ | b <;> simp
    cases (t.split && l == 0) <;> simp [next_joined, next_apart, Check.Parts.near, Check.Parts.far, k.1, k.2, z, blend]
/-- A slot in which no line has a part has no error. -/
theorem empty (hr : RowsHold C P t v) (hs : s < P.terms.slots.val) (hp : ∀ i ∈ Slots.order t, ¬ PartIn P (line P i) s)
    (h0 : s = 0 → t.blocks.val = []) : (inSlot τ s v.points).error C.toChecks = 0 := by
  have lay0 (p : Check.Parts R) (k : ∀ a ∈ p.ys ++ p.yw, a = 0) (b i) : (p.laid C.toChecks b).Y () i = 0 := by
    have z (l : List R) (k : ∀ a ∈ l, a = 0) (i) : l.getD i 0 = 0 := by
      rw [List.getD_eq_getElem?_getD]
      cases e : l[i]? with
      | none => rfl
      | some a => exact k a (List.mem_of_getElem? e)
    simp only [Check.Parts.laid, lay]
    split
    exacts [z _ (fun a m => k a (by simp [m])) _, z _ (fun a m => k a (by simp [m])) _]
  suffices k : (∀ a ∈ (inSlot τ s v.points).ys ++ (inSlot τ s v.points).yw, a = 0) ∧ (inSlot τ s v.points).z = 0 by
    simp only [Check.Parts.error, Triple.error, SeedEngine.inner, lay0 _ k.1, mul_zero, sum_const_zero, zero_sub]
    simp [Check.Parts.laid, k.2]
  refine Levelled.keeps (I := fun l p => (s = 0 → l = 0) → (∀ a ∈ p.ys ++ p.yw, a = 0) ∧ p.z = 0) hs (fun w _ => ?_)
    (fun l p kept z k s0 => ?_) h fun e => by rw [h0 e]; rfl
  · have small : (smalls C P t w).filter (Check.inSlot s) = [] := List.filter_eq_nil_iff.2 fun l m c => by
      obtain ⟨i, -, e, mi, -⟩ := small_facts L ht m
      exact hp i mi (.inl (e ▸ beq_iff_eq.1 c))
    have whole : (wholes C P t w).filter (Check.inSlot s) = [] := List.filter_eq_nil_iff.2 fun l m c => by
      obtain ⟨i, -, e, mi, -⟩ := whole_facts L ht m
      exact hp i mi (.inl (e ▸ beq_iff_eq.1 c))
    refine ⟨by simp +contextual [claim, small, whole], ?_⟩
    simp only [claim, neg_eq_zero]
    refine List.sum_eq_zero fun y hy => ?_
    rcases List.mem_append.1 hy with hy | hy <;> obtain ⟨l, m, rfl⟩ := List.mem_map.1 hy
    · obtain ⟨i, -, e, mi, -, -, a, ea, -⟩ := small_facts L ht m
      have n := List.filter_eq_nil_iff.1 small l m
      rw [Slots.small_at _ _ _ (by simp [ea]), if_neg n, if_neg n, add_zero, add_zero]
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨b, mb, rfl⟩ := List.mem_map.1 hy
      exact if_neg fun c => hp i mi (.inr (.inl ⟨b, e ▸ mb, c⟩))
    · obtain ⟨i, -, e, mi, r, ok, -, -, st⟩ := whole_facts L ht m
      have n := List.filter_eq_nil_iff.1 whole l m
      have k := hr i mi
      have k' := ok.2.2.2
      unfold linearIn
      cases c : l.1.slot with
      | some a => exact if_neg fun e => n ((slot_of c).2 e)
      | none =>
        simp only [← e, c, ring_whole r] at k k'
        have := k.2 s (e ▸ hp i mi)
        rw [row, k'.2.1, st] at this
        exact mul_eq_zero_of_right _ (by simpa using this)
  · have s0 : s ≠ 0 := fun e => by simpa using s0 e
    obtain ⟨k, z⟩ := k fun e => absurd e s0
    refine ⟨fun a m => ?_, by simp [Check.Parts.next, Triple.next, Check.Parts.laid, s0, z]⟩
    simp only [Check.Parts.next, ← List.map_append] at m
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
    simp only [Triple.next, fold, lay0 _ k, mul_zero, sum_const_zero]
end

end Refine.SeedEngineFirm.Honest.Track
