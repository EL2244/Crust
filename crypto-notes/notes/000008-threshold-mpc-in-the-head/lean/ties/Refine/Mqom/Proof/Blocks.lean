import Refine.Mqom.Proof.Basic
/-! blocks.rs -/
namespace Refine.Mqom
open Faest hiding Params
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom
variable {P : Params} {p : params.Params} {D : K → K → K}

theorem extend_spec {T : Type} (c : core.clone.Clone T) (v : alloc.vec.Vec T) (s : Slice T)
    (hc : ∀ x ∈ s.val, c.clone x = ok x) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice c v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  obtain ⟨s', e, rfl⟩ := spec_imp_exists (Slice.clone_spec hc)
  unfold alloc.vec.Vec.extend_from_slice
  rw [dite_eq_left h]
  split <;> rename_i e' <;> simp [e] at e'
  simp [e']

theorem array_spec (N : Usize) (b : Slice U8) (start : Usize) (h : start.val + N.val ≤ b.val.length) :
    blocks.array N b start ⦃ a => a.val = (b.val.drop start.val).take N.val ⦄ := by
  unfold blocks.array; step*
  · simp [*, List.slice]; omega
  · subst_vars
    rw [Array.from_slice_val _ _ (by scalar_tac)]
    simp [*, List.slice]

theorem parse_blocks_spec (b : Slice U8) :
    blocks.parse b ⦃ v => v.val = tab (b.val.length / 16) (blockAt (bits b.val)) ⦄ := by
  unfold blocks.parse blocks.parse_loop; step; step as ⟨n, hn⟩
  refine index_loop _ (fun k v => v.val = tab k (blockAt (bits b.val))) _ _ _ _ (by simp) (by simp [tab, alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro i it it' v hi e hv
    have hl : v.val.length = i.val := by simp [hv, tab]
    simp only [blocks.parse_loop.body, e]
    step; step with array_spec; step*
    simp [*, tab, List.range_succ, blockAt, bits_take, bits_drop, Faest.ofBits_take, ← Nat.mul_assoc]
  · intro it it' v e hv
    simp [blocks.parse_loop.body, e, hv, hn]

theorem append_spec (b : alloc.vec.Vec U8) (l : Slice K) (h : b.val.length + 16 * l.val.length ≤ Usize.max) :
    blocks.append b l ⦃ v => bits v.val = bits b.val ++ l.val.flatMap (toBits ·.val) ∧
      v.val.length = b.val.length + 16 * l.val.length ⦄ := by
  unfold blocks.append blocks.append_loop
  refine index_loop _ (fun k v => bits v.val = bits b.val ++ (l.val.take k).flatMap (toBits ·.val) ∧
    v.val.length = b.val.length + 16 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi e ⟨h1, h2⟩
    simp only [blocks.append_loop.body, e]
    step as ⟨g, hg⟩; step as ⟨a, ha⟩; step; step with extend_spec
    rw [List.take_succ_eq_append_getElem (by scalar_tac), ← hg]
    clear hg; simp [*]; omega
  · intro it it' v e hv
    simpa [blocks.append_loop.body, e] using hv

theorem append_pairs_spec (b : alloc.vec.Vec U8) (l : Slice (Std.Array K 2#usize))
    (h : b.val.length + 32 * l.val.length ≤ Usize.max) :
    blocks.append_pairs b l ⦃ v => bits v.val = bits b.val ++ (l.val.map pair).flatMap pairBits ∧
      v.val.length = b.val.length + 32 * l.val.length ⦄ := by
  unfold blocks.append_pairs blocks.append_pairs_loop
  refine index_loop _ (fun k v => bits v.val = bits b.val ++ ((l.val.take k).map pair).flatMap pairBits ∧
    v.val.length = b.val.length + 32 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi e ⟨h1, h2⟩
    simp only [blocks.append_pairs_loop.body, e]
    step as ⟨a, ha⟩; step; step with append_spec
    obtain ⟨x, y, hxy⟩ := List.length_eq_two.1 a.property
    rw [List.take_succ_eq_append_getElem (by scalar_tac), ← ha]
    clear ha; simp [*, pair, pairBits]; omega
  · intro it it' v e hv
    simpa [blocks.append_pairs_loop.body, e] using hv

end Refine.Mqom
