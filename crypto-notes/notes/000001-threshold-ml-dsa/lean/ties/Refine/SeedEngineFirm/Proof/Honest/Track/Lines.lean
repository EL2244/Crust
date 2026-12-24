import Refine.SeedEngineFirm.Proof.Honest.Track.Base
/-! # What one line gives to the claims is shared -/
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
variable {x : ℕ → Mem} {v : Mem} {now : ℕ → ℕ → Vec} {K : Line} {l : Line × List R} {s d : ℕ} {c : R}

/-! ## Wires -/
theorem entry_eq (L : Sited C pt slot P) (K : Line) (y : Vec) (i : ℕ) : entry (ringOf C K) K y i = (lanesIn C K y).getD i 0 := by
  unfold ringOf lanesIn entry
  split
  · next e => rw [if_neg (e ▸ L.ne.symm)]
  · simp [Field.on]
theorem scale_dvd (K : Line) (w : ℕ) : scale C t K w ∣ C.shift K.ring := by
  unfold scale; split
  exacts [one_dvd _, dvd_rfl]
theorem scale_whole (L : Sited C pt slot P) (r : K.ring = C.whole) (w : ℕ) : scale C t K w = 1 := by
  unfold scale; rw [r, L.whole.1, ite_self]
theorem on_entry (L : Sited C pt slot P) {w} (h : WireOn C pt slot P t now v K s w) (hc : C.shift K.ring ∣ c) (i : ℕ) :
    On pt slot P s P.terms.f.val (fun j => c * entry (ringOf C K) K (now j w) i) (c * entry (ringOf C K) K (v.points w) i) := by
  simp only [entry_eq L]
  exact Under.at h.2 ((scale_dvd K w).trans hc) i
theorem WireOn.all {w} (h : WireOn C pt slot P t now v K s w) (e : scale C t K w = 1) :
    AllOn pt slot P s (fun j => lanesIn C K (now j w)) (lanesIn C K (v.points w)) := Under.all (e ▸ h.2)
theorem on_lefts (L : Sited C pt slot P) (h : ∀ p ∈ l.1.form.products.val, WireOn C pt slot P t now v l.1 s p.1.val ∧
      ∀ i < width (ringOf C l.1) l.1, C.shift l.1.ring ∣ rowWeight (ringOf C l.1) l i) :
    AllOn pt slot P s (fun j => lefts (ringOf C l.1) (now j) l) (lefts (ringOf C l.1) v.points l) :=
  on_flatMap _ fun p hp => on_map _ fun i hi => on_entry L (h p hp).1 ((h p hp).2 i (List.mem_range.1 hi)) i
theorem on_rights (L : Sited C pt slot P) (h : ∀ p ∈ l.1.form.products.val, WireOn C pt slot P t now v l.1 s p.2.val ∧ scale C t l.1 p.2.val = 1) :
    AllOn pt slot P s (fun j => rights (ringOf C l.1) (now j) l) (rights (ringOf C l.1) v.points l) :=
  on_flatMap _ fun p hp => on_map _ fun i _ => by
    simp only [entry_eq L]; exact (WireOn.all (h p hp).1 (h p hp).2).2 i

/-! ## Lines in a slot -/
/-- The wires of the line are shared in slot s, its parts in their slots, and all hold its reply. -/
structure Row (C : Field R T) (pt slot : ℕ → R) (P : Plan) (t : Test) (x : ℕ → Mem) (v : Mem) (K : Line) (s : ℕ) : Prop where
  own : ∀ w ∈ reads K.form ++ nats K.wire.toList, WireOn C pt slot P t (fun j => (x j).points) v K s w
  sides : ∀ d ∈ K.dot, ∀ a ∈ [d.left.wire, d.right.wire], WireOn C pt slot P t (fun j => (x j).points) v K s a.val
  parts : ∀ a ∈ K.parts.val, WireOn C pt slot P t (fun j => (x j).points) v K (node P a.val).slot.val a.val
  reply : ∀ u ∈ K.public, ∀ j ∈ members (preparers P), (x j).publics u.val = v.publics u.val
theorem row_of (ht : TestOk C P t) (h : RowsOn C pt slot P t x v) {i a} (hi : i ∈ Slots.order t) (e : (line P i).slot = some a) :
    Row C pt slot P t x v (line P i) a.val := by
  have k := h.1 i hi
  simp only [e] at k
  obtain ⟨k1, k2, k3⟩ := k
  refine ⟨fun w m => ?_, fun d ed b m => ?_, fun b m => ?_, k3⟩
  · have := k1 w (by
      simp only [rowWires, nats, List.map_append, List.mem_append] at m ⊢
      exact m.imp_right fun m => .inl (.inl m))
    split at this
    · next p => rwa [(k2 w p).resolve_left fun n => n m] at this
    · exact this
  · have := k1 b.val (by
      simp only [rowWires, nats, List.map_append, List.mem_append, Option.mem_def.1 ed, Option.toList_some, List.flatMap_singleton]
      exact .inr (.inr (List.mem_map_of_mem m)))
    rwa [((ht.lines i hi).2.1 d ed).2.2.2.2.2.1, if_neg (by simp [nats])] at this
  · have m' : b.val ∈ nats (line P i).parts.val := List.mem_map_of_mem m
    have := k1 b.val (by
      simp only [rowWires, nats, List.map_append, List.mem_append] at m' ⊢
      exact .inr (.inl (.inr m')))
    rwa [if_pos m'] at this
theorem Row.pair (h : Row C pt slot P t x v K s) {p} (m : p ∈ K.form.products.val) :
    WireOn C pt slot P t (fun j => (x j).points) v K s p.1.val ∧ WireOn C pt slot P t (fun j => (x j).points) v K s p.2.val :=
  ⟨h.own _ (by simp [reads, (Slots.pair_mem m).1]), h.own _ (by simp [reads, (Slots.pair_mem m).2])⟩
theorem Row.star (h : Row C pt slot P t x v K s) {a} (m : K.form.star = some a) :
    WireOn C pt slot P t (fun j => (x j).points) v K s a.1.val ∧ WireOn C pt slot P t (fun j => (x j).points) v K s a.2.val :=
  ⟨h.own _ (by simp [reads, starWires, m]), h.own _ (by simp [reads, starWires, m])⟩
theorem on_plain (L : Sited C pt slot P) (h : Row C pt slot P t x v K s) (hc : C.shift K.ring ∣ c) (i : ℕ) :
    On pt slot P s P.terms.f.val (fun j => c * plain (ringOf C K) (x j) K i) (c * plain (ringOf C K) v K i) := by
  simp only [plain, mul_sub]
  refine OnCurve.sub (OnCurve.sub ?_ ?_) ?_
  · cases e : K.form.linear with
    | none => exact OnCurve.const ..
    | some u => exact on_entry L (h.own _ (by simp [reads, formWires, e])) hc i
  · cases e : K.wire with
    | none => exact OnCurve.const ..
    | some u => exact on_entry L (h.own _ (by simp [nats, e])) hc i
  · cases e : K.public with
    | none => exact OnCurve.const ..
    | some u => exact (OnCurve.const ..).congr (fun j hj => by simp only [Option.elim, h.reply u e j hj]) rfl
theorem on_side {S y} {e : List R} (h : ListOn pt slot S s d y e) (u : program.View) (n i b o : ℕ) :
    Batch.OnCurve pt (slot s) S d (fun j => sideLane (y j) u n i b o) (sideLane e u n i b o) := by
  refine OnCurve.congr (y := fun j => (Batch.entryOf u (e.length / n) i b).elim 0 fun k => (y j).getD (k * n + o) 0) ?_
    (fun j hj => by rw [sideLane, h.1 j hj]) rfl
  unfold sideLane
  cases Batch.entryOf u (e.length / n) i b
  exacts [OnCurve.zero .., h.2 _]
theorem on_starOf {y y' e e'} {w : R} (h : Under pt slot P c s y e) (h' : Under pt slot P c s y' e') (hw : c ∣ w) {n i : ℕ} (hi : i < n) :
    On pt slot P s (2 * P.terms.f.val) (fun j => w * (starOf n (y j) (y' j)).getD i 0) (w * (starOf n e e').getD i 0) := by
  refine OnCurve.congr (y := fun j => w * starAt (e'.length / 256) ((y j).getD · 0) ((y' j).getD · 0) (i / 256) (i % 256)) ?_
    (fun j hj => by rw [starOf, getD_range_map, if_pos hi, Under.length h' hj]) (by rw [starOf, getD_range_map, if_pos hi])
  simp only [starAt, mul_sum]
  exact OnCurve.sum _ fun k _ => OnCurve.sum _ fun b _ => ((Under.two h h' hw (256 * (e'.length / 256 * (i / 256) + k) + (b + i % 256) % 256)
    (256 * k + b)).mul_left (if b + i % 256 < 256 then 1 else -1)).congr (fun j _ => by ring) (by ring)
/-- A line with products or a star has no dot. -/
theorem undotted (ok : LineOk P K) (h : K.form.products.val ≠ [] ∨ K.form.star ≠ none) : K.dot = none :=
  Option.eq_none_iff_forall_not_mem.2 fun d e => h.elim (· (ok.2.1 d e).2.2.2.1) (· (ok.2.1 d e).2.2.2.2.1)

/-! ## Small lines -/
/-- The weights that a small line takes are multiples of its factor. -/
def Fed (C : Field R T) (l : Line × List R) : Prop := ∀ g < l.1.dot.elim (upto l.1.count.val C.pack)
  (fun d => (asRead d C.pack).rows.val * d.outer.val), C.shift l.1.ring ∣ l.2.getD g 0
theorem Fed.row (h : Fed C l) (e : l.1.dot = none) {i} (hi : i < C.pack * upto l.1.count.val C.pack) :
    C.shift l.1.ring ∣ rowWeight (C.on l.1) l i := by
  rw [rowWeight, if_pos (show l.1.ring = (C.on l.1).small from rfl)]
  exact (h _ (by rw [e]; exact Nat.div_lt_of_lt_mul hi)).mul_right _
section Small
variable (L : Sited C pt slot P) (r : K.ring ≠ C.whole)
include r
theorem ring_small : ringOf C K = C.on K := if_neg r
theorem lanes_small (y : Vec) : lanesIn C K y = C.lanes y := if_neg r
include L
theorem on_row (h : Row C pt slot P t x v K s) (hc : C.shift K.ring ∣ c) (hd : P.terms.f.val ≤ d)
    (hm : Slots.Multiplies K → d = 2 * P.terms.f.val) {i} (hi : i < K.count.val) :
    On pt slot P s d (fun j => c * row (C.on K) (x j) K i) (c * row (C.on K) v K i) := by
  rw [← ring_small r]
  simp only [row, mul_add, ← List.sum_map_mul_left, entry_eq L]
  refine OnCurve.add (OnCurve.add (OnCurve.list_sum _ fun p m => ?_) ((on_plain L h hc i).mono hd)) ?_
  · rw [hm (.inr (.inl (List.ne_nil_of_mem m)))]
    exact Under.two (Under.mono (h.pair m).1.2 (scale_dvd ..)) (Under.mono (h.pair m).2.2 (scale_dvd ..)) hc i i
  · cases e : K.form.star with
    | none => exact OnCurve.const ..
    | some a =>
      have a1 := Under.mono (h.star e).1.2 (scale_dvd ..)
      have a2 := Under.mono (h.star e).2.2 (scale_dvd ..)
      simp only [lanes_small r] at a1 a2
      rw [hm (.inr (.inr (by simp [e]))), ring_small r]
      exact on_starOf a1 a2 hc hi
end Small
section Small
variable (L : Sited C pt slot P) (r : l.1.ring ≠ C.whole) (ok : LineOk P l.1) (hw : Fed C l) {a : ℕ} (h : Row C pt slot P t x v l.1 a)
include L r ok hw h
theorem on_stars (h0 : t.blocks.val ≠ []) : AllOn pt slot P a (fun j => Slots.starLefts C (x j).points l) (Slots.starLefts C v.points l) ∧
    AllOn pt slot P a (fun j => starRights C.toChecks (x j).points l) (starRights C.toChecks v.points l) := by
  unfold Slots.starLefts starRights
  cases e : l.1.form.star with
  | none => exact ⟨on_nil, on_nil⟩
  | some p =>
    have a1 := Under.mono (h.star e).1.2 (scale_dvd ..)
    have a2 := WireOn.all (h.star e).2 (if_pos (.inr ⟨h0, p, by simp [e], rfl⟩))
    simp only [lanes_small r] at a1 a2
    simp only [Option.toList_some, List.flatMap_singleton]
    refine ⟨on_congr (on_map _ fun b _ => OnCurve.sum _ fun i hi => ?_) fun j hj => by rw [a2.1 j hj], a2⟩
    simp only [← mul_assoc]
    exact Under.at a1 ((hw.row (undotted ok (.inr (by simp [e]))) ((mem_range.1 hi).trans_le (le_mul_upto _ L.pack))).mul_right _) _
theorem on_dots : AllOn pt slot P a (fun j => dotLefts C.toChecks (x j).points l) (dotLefts C.toChecks v.points l) ∧
    AllOn pt slot P a (fun j => dotRights C.toChecks (x j).points l) (dotRights C.toChecks v.points l) := by
  unfold dotLefts dotRights
  cases e : l.1.dot with
  | none => exact ⟨on_nil, on_nil⟩
  | some d =>
    have k (w) (m : w ∈ [d.left.wire, d.right.wire]) : AllOn pt slot P a (fun j => C.lanes ((x j).points w.val)) (C.lanes (v.points w.val)) := by
      simpa only [lanes_small r] using WireOn.all (h.sides d e w m) (if_pos (.inl ⟨d, e, by rcases List.mem_pair.1 m with rfl | rfl <;> simp⟩))
    simp only [Option.toList_some, List.flatMap_singleton]
    exact ⟨on_map _ fun n _ => OnCurve.sum _ fun _ _ => (on_side (k _ (by unfold asRead; split <;> simp [swapped])) ..).mul_left _,
      on_map _ fun n _ => OnCurve.sum _ fun _ _ => (on_side (k _ (by unfold asRead; split <;> simp [swapped])) ..).mul_left _⟩
theorem on_parts (s : ℕ) : On pt slot P s P.terms.f.val (fun j => partsIn (C.on l.1) P (x j) s l) (partsIn (C.on l.1) P v s l) := by
  refine OnCurve.list_sum _ fun b m => ?_
  split
  · next e =>
    refine OnCurve.sum _ fun i hi => ?_
    have d : l.1.dot = none := Option.eq_none_iff_forall_not_mem.2 fun d ed => List.ne_nil_of_mem m (ok.2.1 d ed).2.2.2.2.2.1
    have := on_entry L (e ▸ h.parts b m) (hw.row d ((mem_range.1 hi).trans_le (le_mul_upto _ L.pack))) i
    rwa [ring_small r] at this
  · exact OnCurve.zero ..
theorem on_own (hd : P.terms.f.val ≤ d) (hm : t.blocks.val = [] → Slots.Multiplies l.1 → d = 2 * P.terms.f.val) :
    On pt slot P a d (fun j => Slots.ownRows C t (x j) false l) (Slots.ownRows C t v false l) := by
  unfold Slots.ownRows
  split
  · next e =>
    refine OnCurve.sum _ fun i hi => ?_
    have hc := hw.row e ((mem_range.1 hi).trans_le (le_mul_upto _ L.pack))
    split
    · next k => exact on_row L r h hc hd (hm k.1) (mem_range.1 hi)
    · exact (ring_small r ▸ on_plain L h hc i).mono hd
  · exact OnCurve.zero ..
theorem on_dotPlain : On pt slot P a P.terms.f.val (fun j => dotPlain (C.on l.1) (x j) l) (dotPlain (C.on l.1) v l) := by
  unfold dotPlain
  cases e : l.1.dot with
  | none => exact OnCurve.zero ..
  | some d =>
    simp only [Option.elim_some, overLanes, mul_sum, mul_left_comm (l.2.getD _ 0)]
    refine OnCurve.sum _ fun p hp => OnCurve.sum _ fun o ho => OnCurve.sum _ fun _ _ => OnCurve.mul_left ?_ _
    refine ring_small r ▸ on_plain L h (hw _ ?_) _
    rw [e]
    exact lt_of_lt_of_le (by rw [Nat.succ_mul]; exact Nat.add_lt_add_left (mem_range.1 ho) _) (Nat.mul_le_mul_right _ (mem_range.1 hp))
end Small

end Refine.SeedEngineFirm.Honest.Track
