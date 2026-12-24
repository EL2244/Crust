import Sylvanite.Proof.Leak.Bound.Hasher
/-! Further library functions. -/
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
namespace Sylvanite.Leak.Bound
open core.slice.index
variable {α : Type} {R : α → Prop} {n : Usize}

theorem array_index_mut {I} {inst : SliceIndex I (Slice α) (Slice α)} {a : Array α n} {i} {P : Slice α → Prop} (h : All R a.val)
    (v : V (Slice.index_mut inst a.to_slice i) fun r => P r.1 ∧ Back R FS Slice.val (fun _ => a.to_slice.val.length) r.2) :
    V (Std.core.array.Array.index_mut (core.ops.index.IndexMutSlice inst) a i)
      fun r => P r.1 ∧ Back R FS Array.val (fun _ => a.val.length) r.2 := by
  intro p hp
  obtain ⟨⟨s, f⟩, e1, e2⟩ := bind_eq_ok hp
  obtain rfl := Result.ok_injective e2
  obtain ⟨h1, h2⟩ := v _ e1
  exact ⟨h1, fun S hS y r => (LV.lift.to_slice_mut h _ rfl).2.2 S hS _ (h2 S hS y r).1⟩

theorem LV.core.array.Array.index_mut.range {a : Array α n} (i) (h : All R a.val) :
    V (Std.core.array.Array.index_mut (core.ops.index.IndexMutSlice (SliceIndexRangeUsizeSlice α)) a i) fun r =>
      All R r.1.val ∧ r.1.val.length = i.end.val - i.start.val ∧ i.start.val ≤ i.end.val ∧ i.end.val ≤ a.val.length ∧ Back R FS Array.val (fun _ => a.val.length) r.2 := fun r e => by
  have := array_index_mut (P := fun s => All R s.val ∧ s.val.length = i.end.val - i.start.val ∧ i.start.val ≤ i.end.val ∧ i.end.val ≤ a.val.length) h (fun r e => by
    have := LV.core.slice.index.Slice.index_mut.range i (PV.Array.to_slice h).1 r e
    simp only [to_slice_val] at this ⊢; tauto) r e
  tauto

theorem LB.core.slice.Slice.fill [Wt] {S : α → Prop} {c : core.clone.Clone α} {cl : α → Trace} {m : ℕ} {k : Cost}
    (hc : ∀ a, R a → B (c.clone a) (cl a) S k) {s : Slice α} {x : α} (h : R x) (hm : s.val.length ≤ m) :
    B (Std.core.slice.Slice.fill c s x) (Prim.core.slice.Slice.fill c cl s x)
      (fun r => All S r.val ∧ r.val.length = s.val.length) (k.smul m) := fun o e => by
  obtain ⟨⟨t, ht⟩, e1, e2⟩ := bind_eq_ok e
  obtain rfl := Result.ok_injective e2
  simp only [Slice.from_val, Prim.core.slice.Slice.fill]
  rcases mapM_const e1 with ⟨h1, h2⟩ | ⟨v, h1, h2⟩ <;> simp only at h2 <;> subst h2
  · rw [h1]; exact ⟨⟨All.nil _, rfl⟩, W.nil _⟩
  · have := hc x h v h1
    exact ⟨⟨All.replicate _ this.1, by simp⟩,
      W.flatMap (fun y hy => List.eq_of_mem_replicate hy ▸ this.2) (by simpa)⟩

end Sylvanite.Leak.Bound
