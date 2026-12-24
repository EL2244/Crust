import Refine.SeedEngine.Proof.Keys.Members
/-! # Sorting, and dropping repeats -/
noncomputable section
namespace Refine.SeedEngine.Proof.Covers
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine

theorem put_spec (x : U32) (l : List U32) (h : (nats l).Pairwise (· ≤ ·)) : core.slice.putSorted core.cmp.OrdU32 x l
    ⦃ m => (nats m.val).Pairwise (· ≤ ·) ∧ ∀ y, y ∈ nats m.val ↔ y = x.val ∨ y ∈ nats l ⦄ := by
  induction l with
  | nil => simp [core.slice.putSorted, nats, eq_comm]
  | cons y l ih =>
    simp only [nats, List.map_cons, List.pairwise_cons] at h ih ⊢
    rw [core.slice.putSorted]
    have e : core.cmp.OrdU32.cmp y x = ok (compare y.val x.val) := rfl
    rw [e, bind_tc_ok]
    split
    · have c : y.val < x.val := Nat.compare_eq_lt.1 ‹_›
      refine spec_bind (ih h.2) fun m hm => (spec_ok _).2 ?_
      simp only [List.map_cons, List.pairwise_cons, List.mem_cons, hm.2]
      refine ⟨⟨?_, hm.1⟩, fun z => by tauto⟩
      rintro z (rfl | hz)
      exacts [c.le, h.1 z hz]
    · have c : x.val ≤ y.val := not_lt.1 (mt Nat.compare_eq_lt.2 ‹_›)
      refine (spec_ok _).2 ?_
      simp only [List.map_cons, List.pairwise_cons, List.mem_cons]
      refine ⟨⟨?_, h⟩, fun z => trivial⟩
      rintro z (rfl | hz)
      exacts [c, c.trans (h.1 z hz)]

theorem sorted_spec (l : List U32) : core.slice.sorted core.cmp.OrdU32 l
    ⦃ m => (nats m.val).Pairwise (· ≤ ·) ∧ ∀ y, y ∈ nats m.val ↔ y ∈ nats l ⦄ := by
  induction l with
  | nil => simp [core.slice.sorted, nats]
  | cons x l ih =>
    rw [core.slice.sorted]
    refine spec_bind ih fun m hm => spec_bind (put_spec x m.val hm.1) fun r hr => (spec_ok _).2 ⟨hr.1, fun y => ?_⟩
    rw [hr.2, hm.2]
    simp [nats]

theorem kept_spec (x : U32) (l : List U32) (h : (nats (x :: l)).Pairwise (· ≤ ·)) : alloc.vec.keptAfter core.cmp.PartialEqU32 x l
    ⦃ m => (nats (x :: m.val)).Pairwise (· < ·) ∧ ∀ y, y ∈ nats (x :: m.val) ↔ y ∈ nats (x :: l) ⦄ := by
  induction l generalizing x with
  | nil => simp [alloc.vec.keptAfter, nats]
  | cons y l ih =>
    rw [alloc.vec.keptAfter]
    have e : core.cmp.PartialEqU32.eq y x = ok (decide (y = x)) := by simp
    rw [e, bind_tc_ok]
    split
    · obtain rfl : y = x := by simpa using ‹decide (y = x) = true›
      refine spec_bind (ih y h.of_cons) fun m hm => (spec_ok _).2 ⟨hm.1, fun z => ?_⟩
      rw [hm.2]
      simp [nats]
    · have ne : y.val ≠ x.val := fun c => ‹¬ decide (y = x) = true› (by simpa using UScalar.eq_of_val_eq c)
      refine spec_bind (ih y h.of_cons) fun m hm => (spec_ok _).2 ⟨List.pairwise_cons.2 ⟨fun z hz => ?_, hm.1⟩, fun z => ?_⟩
      · have a : x.val ≤ y.val := (List.pairwise_cons.1 h).1 _ List.mem_cons_self
        have b : y.val ≤ z := by
          rcases List.mem_cons.1 ((hm.2 z).1 hz) with rfl | c
          exacts [le_rfl, (List.pairwise_cons.1 h.of_cons).1 _ c]
        show x.val < z
        omega
      · exact List.mem_cons.trans ((or_congr_right (hm.2 z)).trans List.mem_cons.symm)

theorem sort_spec (s : Slice U32) : core.slice.Slice.sort_unstable core.cmp.OrdU32 s
    ⦃ r => (nats r.val).Pairwise (· ≤ ·) ∧ ∀ y, y ∈ nats r.val ↔ y ∈ nats s.val ⦄ :=
  spec_bind (sorted_spec s.val) fun _ hm => (spec_ok _).2 (by rw [Slice.from_val]; exact hm)

theorem dedup_spec (v : alloc.vec.Vec U32) (h : (nats v.val).Pairwise (· ≤ ·)) : alloc.vec.Vec.dedup Global core.cmp.PartialEqU32 v
    ⦃ r => (nats r.val).Pairwise (· < ·) ∧ ∀ y, y ∈ nats r.val ↔ y ∈ nats v.val ⦄ := by
  unfold alloc.vec.Vec.dedup
  split
  · rename_i e
    simp [e, nats]
  · rename_i x l e
    refine spec_bind (kept_spec x l (e ▸ h)) fun m hm => (spec_ok _).2 ?_
    rw [alloc.vec.Vec.from_val, e]
    exact hm

end Refine.SeedEngine.Proof.Covers
