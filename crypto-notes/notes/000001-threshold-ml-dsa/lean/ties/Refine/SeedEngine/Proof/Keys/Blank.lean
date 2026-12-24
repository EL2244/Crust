import Refine.SeedEngine.Statement.Keys
import Refine.SeedEngine.Proof.Hash
/-! # The test on bytes that are all zero -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical

theorem blank_spec (a : Slice U8) : keys.blank a ⦃ r => (r = true ↔ ∀ x ∈ a.val, x.val = 0) ⦄ := by
  unfold keys.blank
  have key : keys.blank_loop ⟨0#usize, a.len⟩ a 0#u8 ⦃ r => (r.val = 0 ↔ ∀ j < a.val.length, a.val[j]!.val = 0) ⦄ := by
    unfold keys.blank_loop
    refine index_loop _ (fun k x => x.val = 0 ↔ ∀ j < k, a.val[j]!.val = 0) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' x hi e hx
      have hl : i.val < a.val.length := by simpa using hi
      simp only [keys.blank_loop.body, e, bind_tc_ok]
      step as ⟨u, hu⟩
      step as ⟨y, hy⟩
      refine ⟨y, rfl, ?_⟩
      have e1 : a.val[i.val]! = u := by rw [hu]; simp_lists
      rw [hy, UScalar.val_or, Nat.or_eq_zero_iff, hx, Nat.forall_lt_succ_right, e1]
    · intro it it' x e hx
      simp only [keys.blank_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨x, rfl, by simpa using hx⟩
  step with key as ⟨r, hr⟩
  step as ⟨c, hc⟩
  rw [hc, decide_eq_true_iff, UScalar.eq_equiv, show (0#u8 : U8).val = 0 from rfl, hr, List.forall_mem_iff_forall_getElem]
  exact ⟨fun k j h => by simpa [h] using k j h, fun k j h => by simpa [h] using k j h⟩
theorem zeros_iff (s : Array U8 64#usize) : bytes s.val = List.replicate 64 0 ↔ ¬ ∃ x ∈ s.val, x.val ≠ 0 := by
  have l : s.val.length = 64 := s.property
  rw [List.eq_replicate_iff, bytes_length]
  simp only [l, true_and, bytes, List.forall_mem_map, not_exists, not_and, not_not]
  exact forall₂_congr fun x _ => by rw [Fin.ext_iff]; rfl
theorem blank_eq (s : Array U8 64#usize) : keys.blank s.to_slice = ok (decide (bytes s.val = List.replicate 64 0)) := by
  obtain ⟨b, e, h⟩ := spec_imp_exists (blank_spec s.to_slice)
  rw [to_slice_val] at h
  refine e.trans (congrArg ok (Bool.eq_iff_iff.2 (h.trans (Iff.trans ?_ decide_eq_true_iff.symm))))
  rw [zeros_iff]
  simp

end Refine.SeedEngine.Proof
