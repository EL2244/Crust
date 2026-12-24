import Refine.Aggregate.Proof.Load.Loop
namespace Refine.Aggregate.Load.Lanes
open Aeneas Aeneas.Std Result Aeneas.Std.WP

def g {N : Usize} (k : Std.Array U64 N) : ℕ → ℕ := fun j => k.val[j]!.val
theorem g_get {N : Usize} (k : Std.Array U64 N) (j : ℕ) (h) : (k.val[j]'h).val = g k j := by
  show _ = (k.val[j]!).val
  rw [getElem!_pos k.val j h]
theorem g_make {N : Usize} (l : List U64) (h) (j : ℕ) : g (Array.make N l h) j = l[j]!.val := by
  unfold g; simp
theorem g_zero (j : ℕ) (h : j < 4) : g (Array.repeat 4#usize 0#u64) j = 0 := by
  interval_cases j <;> simp [g]
theorem word_spec {N : Usize} (k : Std.Array U64 N) (i : Usize) (h : i.val < N.val) :
    k.index_usize i ⦃ x => x.val = g k i.val ⦄ := by
  step
  simp [g_get, *]
theorem slice_spec {α : Type} [Inhabited α] (s : Slice α) (i : Usize) (h : i.val < s.val.length) :
    s.index_usize i ⦃ x => x = s.val[i.val]! ⦄ := by
  step
  simp [*]
theorem vec_spec {α : Type} [Inhabited α] (s : alloc.vec.Vec α) (i : Usize) (h : i.val < s.val.length) :
    s.index_usize i ⦃ x => x = s.val[i.val]! ⦄ := by
  step
  simp [*]
attribute [local step] word_spec slice_spec vec_spec

theorem cast_usize {src : UScalarTy} (x : UScalar src) (h : x.val < 2 ^ 32) : (UScalar.cast .Usize x).val = x.val := by
  have := System.Platform.numBits_eq
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (h.trans_le (Nat.pow_le_pow_right two_pos (by simp only [UScalarTy.numBits]; omega)))]
theorem cast_u32 {src : UScalarTy} (x : UScalar src) (h : x.val < 2 ^ 32) : (UScalar.cast .U32 x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using h)]
theorem cast_u64 (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  have := System.Platform.numBits_eq
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (x.hBounds.trans_le (Nat.pow_le_pow_right two_pos (by simp only [UScalarTy.numBits]; omega)))]
theorem from_u32_spec (x : U32) : lift (core.convert.num.FromU64U32.from x) ⦃ y => y.val = x.val ⦄ := by
  refine (spec_ok _).2 ?_
  simp only [core.convert.num.FromU64U32.from]
  show (x.bv.setWidth 64).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (x.bv.isLt.trans_le (by decide))]
theorem usize_max : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac

@[simp, grind =] theorem deref_val {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by
  simp [alloc.vec.Vec.deref]
@[step] theorem deref_mut_spec {α : Type} (v : alloc.vec.Vec α) :
    lift (alloc.vec.Vec.deref_mut v) ⦃ s back => s.val = v.val ∧ ∀ s', (back s').val = s'.val ⦄ :=
  (spec_ok _).2 ⟨rfl, fun _ => rfl⟩
theorem vec_clone_spec {α : Type} (inst : core.clone.Clone α) (v : alloc.vec.Vec α) (h : ∀ x, inst.clone x = ok x) :
    alloc.vec.CloneVec.clone inst v ⦃ r => r = v ⦄ := by
  unfold alloc.vec.CloneVec.clone
  step with Slice.clone_spec (fun x _ => h x) as ⟨s, hs⟩
  subst hs; rfl

theorem mem_get {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : l[i]! ∈ l := by
  rw [getElem!_pos l i h]; exact List.getElem_mem h

def Small {N : Usize} (i : ℕ) (l : List (Std.Array U64 N)) : Prop := ∀ k ∈ l, g k i < 2 ^ 32 ∧ g k (i + 1) < 2 ^ 32
theorem Small.push {N : Usize} {i : ℕ} {l : List (Std.Array U64 N)} {k} (h : Small i l) (h1 : g k i < 2 ^ 32)
    (h2 : g k (i + 1) < 2 ^ 32) : Small i (l ++ [k]) := fun x hx => by
  rcases List.mem_append.1 hx with hx | hx
  · exact h x hx
  · rw [List.mem_singleton.1 hx]; exact ⟨h1, h2⟩
theorem Small.zero {N : Usize} {l : List (Std.Array U64 N)} (h : Small 0 l) {i : ℕ} (hi : i < l.length) :
    g l[i]! 0 < 2 ^ 32 ∧ g l[i]! 1 < 2 ^ 32 := h _ (mem_get hi)
theorem Small.perm {N : Usize} {i : ℕ} {l l' : List (Std.Array U64 N)} (h : Small i l) (p : l'.Perm l) : Small i l' :=
  fun x hx => h x (p.subset hx)

end Refine.Aggregate.Load.Lanes
