import Refine.SeedEngineFirm.Proof.Dispute.Reader
import Refine.SeedEngineFirm.Proof.Dispute.Curves
/-! # The setting, and values -/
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
open Refine.SeedEngineFirm.Proof

/-- What both sides have for a batch, and for one test. -/
structure On (C : Dead R T) (I : field.Whole T) (u : sums.View) (b : Seen) : Prop where
  words : Words64
  laws : Laws C b.P I
  sees : Sees u b
  facts : Facts b u.views.val.length
structure OnTest (C : Dead R T) (I : field.Whole T) (u : sums.View) (v : View R) : Prop extends On C I u v.toSeen where
  test : TestFacts C v u.views.val.length

/-! ## Values -/
theorem whole_eq (ring : Ring) : program.Ring.whole ring = ok (decide (IsWhole ring)) := by
  cases ring <;> exact congrArg ok (by symm; first | (apply decide_eq_true; exact trivial) | (apply decide_eq_false; exact id))
theorem planes_spec (x : U64) (m : Usize) (hm : m.val ≤ 8) : sums.planes x m ⦃ r => nats r.val = (List.range m.val).map fun c => x.val / 2 ^ c % 2 ⦄ := by
  unfold sums.planes sums.planes_loop
  refine spec_bind (fromElem_spec _ 0#u64 rfl m) fun out eo => spec_mono (set_loop (·.val) _ (fun c (a : U64) => a.val = x.val / 2 ^ c % 2)
    (fun _ => True) _ _ _ (by simp) (by simp [eo]) trivial ?_ ?_) fun r ⟨l, _, h, _⟩ => map_of_get (by simp [l, eo]) fun j hj => h j (by simp) hj
  · intro c it it' v _ hc e lv _ _
    simp only [sums.planes_loop.body, e, lift, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨y, ey⟩
    refine spec_bind (alloc.vec.Vec.index_mut_usize_spec v c (by simp [lv, eo, hc])) ?_
    rintro ⟨_, back⟩ ⟨-, eb⟩
    exact (spec_ok _).2 ⟨_, y &&& 1#u64, rfl, by rw [show back = _ from eb]; simp, by rw [Rust.Scalar.and_low (k := 1) rfl, ey, Nat.shiftRight_eq_div_pow, pow_one]⟩
  · intro it it' v e
    simp [sums.planes_loop.body, e]
variable {P : Plan} {base : field.Base} (L : Laws C P I) (hP : Valid P.terms) (hb : IsBase C P base)
include L hP hb
theorem value_small {a y} (h : Loose C a y) : sums.Value.impl.small I base a ⦃ r => r.small = a ∧ C.Is r.whole y ⦄ :=
  spec_bind (L.small base a y hb h) fun _ ht => (spec_ok _).2 ⟨rfl, ht⟩
theorem value_of {ring planes} {count i : Usize} {d x} (hr : ring = C.whole ∨ C.narrow ring) (hp : planes = 1 ∨ planes = deg P)
    (h : IsVec (deg P) planes ring count.val d x) (t : x.There) (h22 : ∀ h l, x = .two h l → h ≤ 22) (hi : i.val < count.val) :
    sums.Value.of I base ring d count i ⦃ r => IsValue C (IsWhole ring) r (C.lane ring x i.val) ⦄ := by
  have S := L.smalls hP base hb
  unfold sums.Value.of IsValue Dead.lane
  rcases hr with rfl | hr
  · have w := L.shape.2.2.2.2.2.2.2.1
    simp only [whole_eq, w, decide_true, bind_tc_ok, if_true]
    exact spec_bind (L.whole.of _ _ _ _ _ h t) fun s hs => spec_bind (slice_is hs.1 i (hs.2 ▸ hi)) fun a ha => (spec_ok _).2 ⟨ha, rfl⟩
  · have w := (L.narrow _ hr).1
    simp only [whole_eq, w, decide_false, bind_tc_ok, if_false, Bool.false_eq_true]
    exact spec_bind (S.lane _ _ _ _ _ _ hr hp h t h22 hi) fun a ha => spec_mono (value_small L hP hb (S.near _ _ ha).loose) fun r e =>
      ⟨e.2, e.1 ▸ ha⟩
theorem value_minus {w a a' x y} (h : IsValue C w a x) (h' : IsValue C w a' y) : sums.Value.minus I a base a' ⦃ r => IsValue C w r (x - y) ⦄ := by
  have S := L.smalls hP base hb
  have A := L.toAlgebra
  have zero (a : Array U64 8#usize) : nats a.val = List.replicate 8 0 ↔ C.IsPt a 0 := by
    have e : List.replicate C.parts 0 ++ List.replicate (8 - C.parts) 0 = List.replicate 8 0 := by
      rw [← List.replicate_add, Nat.add_sub_cancel' A.shape.2.1]
    exact ⟨fun k => ⟨_, A.zero.1, k.trans e.symm⟩, fun ⟨l, k, k'⟩ => by rw [k', ← A.coords _ _ k, A.coords _ _ A.zero.1, e]⟩
  unfold sums.Value.minus IsValue at *
  by_cases c : w <;> simp only [c, if_true, if_false] at h h' ⊢
  · exact spec_bind (S.sub _ _ _ _ (S.near _ _ ((zero _).1 h.2)) (S.near _ _ ((zero _).1 h'.2))) fun r hr =>
      spec_bind (L.whole.minus' h.1 h'.1) fun t ht => (spec_ok _).2 ⟨ht, (zero _).2 (by simpa using hr)⟩
  · exact spec_bind (S.sub _ _ _ _ (S.near _ _ h.2) (S.near _ _ h'.2)) fun r hr =>
      spec_bind (L.whole.minus' h.1 h'.1) fun t ht => (spec_ok _).2 ⟨ht, hr⟩
theorem value_put {w a x} (h : NearValue C w a x) (whole : Bool) (e : whole = true ↔ w) (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 60) :
    sums.Value.put I a base whole out ⦃ r => bytes r.val = bytes out.val ++ C.put w x ∧ (C.put w x).length = C.size w ⦄ := by
  unfold sums.Value.put
  split
  · next c => obtain rfl := eq_true (e.1 c); exact h.1.2 ▸ L.put _ out h.1.1 ho
  · next c =>
    obtain rfl := eq_false fun k => c (e.2 k)
    exact (L.smalls hP base hb).put _ _ out (by simpa using h.2 : Near C _ _).loose ho
theorem value_data {ring a x} (hr : ring = C.whole ∨ C.narrow ring) (h : IsValue C (IsWhole ring) a x) :
    sums.Value.data I a base ring ⦃ d => C.IsLane (deg P) ring d x ⦄ := by
  unfold sums.Value.data Dead.IsLane
  rcases hr with rfl | hr
  · have w := L.shape.2.2.2.2.2.2.2.1
    simp only [whole_eq, w, decide_true, lift, bind_tc_ok, if_true, L.wrap, spec_ok]
    exact ⟨_, rfl, by simpa [alloc.slice.Slice.into_vec] using h.1.1, by simpa [alloc.slice.Slice.into_vec] using h.1.2⟩
  obtain ⟨w, cls⟩ := L.narrow _ hr
  obtain ⟨l, hl, el⟩ : C.IsPt a.small x := by simpa [w] using h.2
  have co := L.coords _ _ hl
  have em := hb.2.2.1
  have m8 : deg P ≤ 8 := by rcases hb.2.1 with e | e | e <;> omega
  obtain ⟨-, top, parts, -⟩ := L.sizes
  have first (c : ¬ C.Wide) : Array.index_usize a.small 0#usize ⦃ y => l = [y.val] ∧ y.val < C.top ⦄ := by
    refine spec_mono (Array.index_usize_spec _ 0#usize (by simp)) fun y ey => ?_
    obtain ⟨z, rfl⟩ := List.length_eq_one_iff.1 (hl.1.trans (by rw [parts, if_neg c]))
    have : y.val = z := by simpa [nats, ey] using List.getElem_of_eq el (i := 0) (by simp)
    exact ⟨by rw [this], this ▸ hl.2.1 z (by simp)⟩
  simp only [whole_eq, w, decide_false, bind_tc_ok, if_false, Bool.false_eq_true]
  refine spec_bind (Pₘ := fun o => o.isSome = true ↔ C.Wide) (by
    rw [Dead.Wide, ← cls]; cases ring <;> simp [field.width, classOf, IsWhole] at w ⊢) fun o ho => ?_
  cases o
  swap
  · have c := ho.1 rfl
    simp only [if_pos c]
    refine spec_bind (Polys.Ring.array_head a.small base.e.m (by simp; omega)) fun s es => spec_bind (toVec_spec _ (fun _ => rfl) s) fun v ev =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ev, es, co, nats, List.map_take, ← nats, el, List.take_left' (by rw [hl.1, parts, if_pos c, em])]
  have c : ¬ C.Wide := fun e => by simpa using ho.2 e
  simp only [if_neg c]
  refine spec_bind (Pₘ := fun r => r = true ↔ ring ≠ .Bit) (by rw [ne_of_eq _ (ringEq_eq ring .Bit)]; simp) fun ne hne => ?_
  split
  · next k =>
    simp only [if_neg (hne.1 k)]
    refine spec_bind (first c) fun y ⟨e, lt⟩ => ?_
    have : C.top ≤ 256 ^ 3 := L.shape.2.2.2.2.1.trans (Nat.pow_le_pow_right (by norm_num) L.shape.2.2.2.1)
    simp only [lift, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    simp [alloc.slice.Slice.into_vec, co, e, nats, UScalar.cast_val_eq]
    omega
  · next k =>
    obtain rfl : ring = .Bit := by simpa [k] using hne
    simp only [if_true]
    refine spec_bind (first c) fun y ⟨e, _⟩ => spec_bind (planes_spec y base.e.m (by omega)) fun v ev => (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp [ev, em, Dead.coordinate, ← cls, classOf, co, e]

end Refine.SeedEngineFirm.Dispute
