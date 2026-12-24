import Refine.Seed.Statement.Open
import Refine.Seed.Proof.Tree

/-! # The decoder's first tests: ranges, repeated points and full rows -/

namespace Refine.Seed.Proof.Open

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow varve Refine.Seed Rust

theorem reduced_spec (v : Slice U16) : decode.reduced v ⦃ r => (r = true ↔ Reduced v.val) ⦄ := by
  unfold decode.reduced decode.reduced_loop
  apply spec_bind (index_loop _ (fun k (m : U16) => (m.val < 3329 ↔ Reduced (v.val.take k)))
    (fun m : U16 => (m.val < 3329 ↔ Reduced v.val)) _ _ _ (by simp) (by simp [Reduced]) ?_ ?_)
  · intro m hm
    have hP : field.P.val = 3329 := by simp [field.P]
    step as ⟨w, hw⟩
    rw [← hm, decide_eq_true_iff]
    scalar_tac
  · rintro i it it' m hi e h
    unfold decode.reduced_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < v.val.length := by scalar_tac
    step as ⟨x, hx⟩
    step as ⟨m', hm'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hm', max_val, max_lt_iff, h, List.take_succ_eq_append_getElem hi', hx]
    simp only [Reduced, List.forall_mem_append, List.forall_mem_singleton]
  · rintro it it' m e h
    unfold decode.reduced_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩

theorem nodup_iff (l : List U16) : l.Nodup ↔ ∀ j, (h : j < l.length) → l[j] ∉ l.take j := by
  rw [List.nodup_iff_getElem?_ne_getElem?]
  refine ⟨fun h j hj c => ?_, fun h i j hij hj c => ?_⟩
  · obtain ⟨i, hi, e⟩ := List.mem_take_iff_getElem.1 c
    exact h i j (by omega) hj (by rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj, e])
  · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj, Option.some.injEq] at c
    exact h j hj (List.mem_take_iff_getElem.2 ⟨i, by omega, c⟩)

theorem distinct_spec (xs : Slice U16) : decode.distinct xs ⦃ r => (r = true ↔ xs.val.Nodup) ⦄ := by
  unfold decode.distinct decode.distinct_loop
  refine spec_mono (all_loop _ (fun j => ∀ h : j < xs.val.length, xs.val[j] ∉ xs.val.take j) _ _ _ (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e
    unfold decode.distinct_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < xs.val.length := by scalar_tac
    split
    · step as ⟨s, hs⟩
      step as ⟨y, hy⟩
      apply spec_bind (Trees.place_spec s y)
      intro o ho
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      have es : s.val = xs.val.take i.val := by simpa [List.slice] using hs
      have : o.isNone = true ↔ y ∉ s.val := by
        rw [← Option.isNone_map (f := (·.val)), ho, Option.isNone_iff_eq_none, List.idxOf?_eq_none_iff]
      refine this.trans ?_
      rw [es, hy]
      exact ⟨fun c => ⟨‹_›, fun _ => c⟩, fun c => c.2 hi'⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp [*]⟩
  · intro it it' x e
    unfold decode.distinct_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · intro r hr
    rw [hr, nodup_iff]
    exact ⟨fun c j hj => c.2 j (by simp) (by simpa using hj) hj, fun c => ⟨rfl, fun j _ _ hj => c j hj⟩⟩

theorem full_spec (rows : Slice (alloc.vec.Vec U16)) (len : Usize) :
    decode.full rows len ⦃ r => (r = true ↔ ∀ v ∈ rows.val, len.val ≤ v.length ∧ Reduced v.val) ⦄ := by
  unfold decode.full decode.full_loop
  refine spec_mono (all_loop _ (fun j => ∀ h : j < rows.val.length,
    len.val ≤ rows.val[j].length ∧ Reduced rows.val[j].val) _ _ _ (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e
    unfold decode.full_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < rows.val.length := by scalar_tac
    split
    · step as ⟨v, hv⟩
      split
      · step as ⟨v1, hv1⟩
        apply spec_bind (reduced_spec _)
        intro b hb
        refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [hb, deref_val, hv1]
        exact ⟨fun c => ⟨‹_›, fun _ => ⟨by rw [← hv]; scalar_tac, c⟩⟩, fun c => (c.2 hi').2⟩
      · refine (spec_ok _).2 ⟨_, rfl, by simp, fun c => absurd (c.2 hi').1 ?_⟩
        rw [← hv]; scalar_tac
    · exact (spec_ok _).2 ⟨_, rfl, by simp [*]⟩
  · intro it it' x e
    unfold decode.full_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · intro r hr
    rw [hr]
    refine ⟨fun c v hv => ?_, fun c => ⟨rfl, fun j _ _ hj => c _ (List.getElem_mem hj)⟩⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact c.2 j (by simp) (by simpa using hj) hj

end Refine.Seed.Proof.Open
