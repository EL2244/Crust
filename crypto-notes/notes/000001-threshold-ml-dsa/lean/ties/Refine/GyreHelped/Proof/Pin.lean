import Refine.GyreHelped.Proof.Base
/-! # The pin of a key -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Common
open gyre_helped
open List (ofFn)

theorem sizes_eq {N : Usize} (a b : Array Usize N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize a b = ok (decide (nats a.val = nats b.val)) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqUsize a.to_slice b.to_slice
    fun x y => by simp)
  have : a.to_slice = b.to_slice ↔ nats a.val = nats b.val := by
    rw [Slice.eq_iff, to_slice_val, to_slice_val]
    exact (List.map_injective_iff.2 fun _ _ => UScalar.eq_of_val_eq).eq_iff.symm
  have e' : r = decide (nats a.val = nats b.val) := by rw [Bool.eq_iff_iff, h, this]; simp
  rw [← e', ← e]
  simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
theorem words_eq (a b : Slice U32) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU32 a b = ok (decide (a.val = b.val)) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU32 a b fun x y => by simp)
  rw [e, show r = decide (a.val = b.val) by rw [Bool.eq_iff_iff, h, Slice.eq_iff]; simp]
theorem clone_vec {T : Type} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = ok x) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := inst.clone) (s := v.slice) fun x _ => h x)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem pin_ext {x y : key.Pin} : x = y ↔ x.rho.val = y.rho.val ∧ x.t.val = y.t.val ∧ nats x.shape.val = nats y.shape.val := by
  refine ⟨fun e => e ▸ ⟨rfl, rfl, rfl⟩, fun ⟨a, b, c⟩ => ?_⟩
  obtain ⟨r, t, s⟩ := x; obtain ⟨r', t', s'⟩ := y
  rw [Aeneas.Std.Array.ext r r' a, alloc.vec.Vec.ext t t' b,
    Aeneas.Std.Array.ext s s' ((List.map_injective_iff.2 fun _ _ => UScalar.eq_of_val_eq) c)]
theorem matches_eq (x : key.Pin) (p : key.Public) : x.matches p = ok (decide (x = pinOf p)) := by
  have arr (a : Array U8 32#usize) : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) a () =
    ok a.to_slice := rfl
  have vec (v : alloc.vec.Vec U32) : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U32) v () = ok v.slice := rfl
  unfold key.Pin.matches key.Public.shape
  have w : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU32 x.t.slice p.t.slice = ok (decide (x.t.val = p.t.val)) := words_eq _ _
  simp only [arr, vec, slice_eq, w, sizes_eq, bind_tc_ok, to_slice_val, pin_ext, pinOf]
  by_cases a : x.rho.val = p.rho.val <;> by_cases b : x.t.val = p.t.val <;> simp [a, b]
theorem holder_serves (k : key.HolderKey) (p : key.Public) : k.serves p = ok (decide (Pinned k.kid k.pin p)) := by
  unfold key.HolderKey.serves Pinned
  by_cases a : k.kid = p.kid <;> simp [array_eq, matches_eq, a]
theorem helper_serves (k : key.HelperKey) (p : key.Public) : k.serves p = ok (decide (Pinned k.kid k.pin p)) := by
  unfold key.HelperKey.serves Pinned
  by_cases a : k.kid = p.kid <;> simp [array_eq, matches_eq, a]
theorem pin_of (p : key.Public) : key.Pin.of p = ok (pinOf p) := by
  simp [key.Pin.of, key.Public.shape, clone_vec core.clone.CloneU32 fun _ => rfl, pinOf]
theorem pin_copy (x : key.Pin) : x.copy = ok x := by simp [key.Pin.copy, clone_vec core.clone.CloneU32 fun _ => rfl]

variable {P : Setting} {p : key.Public}
theorem IsPublic.pin (hp : IsPublic p P) : IsPin (pinOf p) P := ⟨hp.rho, hp.t, hp.shape⟩
theorem IsPin.serves {kid x} (hp : IsPublic p P) (hk : bytes kid.val = P.kid) (hx : IsPin x P) : Pinned kid x p :=
  ⟨Aeneas.Std.Array.ext _ _ (bytes_injective (hk.trans hp.kid.symm)), pin_ext.2
    ⟨bytes_injective (hx.rho.trans hp.rho.symm), hx.t.left_unique hp.t, hx.shape.trans hp.shape.symm⟩⟩
theorem IsHolderKey.serves (hp : IsPublic p P) {k} {y : HolderKey P} (hk : IsHolderKey k y) : k.serves p = ok true := by
  rw [holder_serves, decide_eq_true (hk.pin.serves hp hk.kid)]
theorem IsHelperKey.serves (hp : IsPublic p P) {k} {y : HelperKey P} (hk : IsHelperKey k y) : k.serves p = ok true := by
  rw [helper_serves, decide_eq_true (hk.pin.serves hp hk.kid)]
theorem one_setting {kid x p'} {P' : Setting} (hp : IsPublic p P) (hp' : IsPublic p' P') (h : Pinned kid x p) (h' : Pinned kid x p') :
    P = P' := by
  obtain ⟨r, t, s⟩ := pin_ext.1 (h.2.symm.trans h'.2)
  have e1 : P.a.1 = P'.a.1 := List.ofFn_injective (hp.rho.symm.trans ((congrArg bytes r).trans hp'.rho))
  obtain ⟨A, hA, -, eA⟩ := hp.matrix
  obtain ⟨A', hA', -, eA'⟩ := hp'.matrix
  have e2 : P.a.2 = P'.a.2 := by rw [← eA, ← eA', Option.mem_unique hA (e1 ▸ hA')]
  have e3 : P.t = P'.t := List.ofFn_injective (hp.t.right_unique (by rw [show p.t.val = p'.t.val from t]; exact hp'.t))
  have e4 : P.kid = P'.kid := hp.kid.symm.trans ((congrArg (bytes ·.val) (h.1.symm.trans h'.1)).trans hp'.kid)
  have e5 := hp.shape.symm.trans (s.trans hp'.shape)
  obtain ⟨⟨a, b⟩, _⟩ := P; obtain ⟨⟨a', b'⟩, _⟩ := P'
  simp only [List.cons.injEq, and_true] at e1 e2 e3 e4 e5
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e5
  subst e1 e2 e3 e4
  rfl
end Refine.GyreHelped
