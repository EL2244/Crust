import Rust.Std.SpecFuns
import Rust.Std.SpecLoop

/-! # Small lemmas on loops, arrays and vectors -/

namespace Refine.Registry.Base
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow

theorem range_loop {σ β : Type} (body : Rust.Span × σ → Result (ControlFlow (Rust.Span × σ) β))
    (e : Usize) (Inv : ℕ → σ → Prop) (post : β → Prop)
    (step : ∀ (i : Usize) it it' s, i.val < e.val → Inv i.val s →
      core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (some i, it') →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ Inv (i.val + 1) s' ⦄)
    (last : ∀ it it' s, Inv e.val s → core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none, it') →
      body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄)
    (a : Usize) (s : σ) (ha : a.val ≤ e.val) (h : Inv a.val s) : loop body (⟨a, e⟩, s) ⦃ post ⦄ :=
  Rust.index_loop body Inv post a e s ha h (fun i it it' s hi hx hI => step i it it' s hi hI hx)
    fun it it' s hx hI => last it it' s hI hx

theorem set_get {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (x : α) (j : ℕ) (h : i.val < n.val) :
    (a.set i x).val[j]! = if j = i.val then x else a.val[j]! := by
  have : a.val.length = n.val := by simp
  rw [Array.set_val_eq]
  split_ifs with c
  · subst c; simp_lists
  · simp_lists

theorem from_u32_spec (x : U32) : lift (core.convert.num.FromU64U32.from x) ⦃ y => y.val = x.val ⦄ := by
  refine (spec_ok _).2 ?_
  simp only [core.convert.num.FromU64U32.from]
  show (x.bv.setWidth 64).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (x.bv.isLt.trans_le (by decide))]

theorem extend_spec {α : Type} (c : core.clone.Clone α) (v : alloc.vec.Vec α) (s : Slice α)
    (hc : ∀ x ∈ s.val, c.clone x = ok x) (h : v.length + s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice c v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  obtain ⟨s', h1, h2⟩ := WP.spec_imp_exists (Slice.clone_spec hc)
  subst h2
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos h]
  split <;> rename_i e <;> simp [h1] at e
  subst e
  simp

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by
  simp [alloc.vec.Vec.deref]

end Refine.Registry.Base
