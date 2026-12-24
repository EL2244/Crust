import Meta.Num
import Sylvanite.Proof.Leak.Bound.Logic
import Sylvanite.Spec.Lemmas.Traced.More
import Sylvanite.TCB.Model.Ct
import Sylvanite.Gen.T.Hasher
open Aeneas Aeneas.Std Result sylvanite_core
set_option linter.dupNamespace false
namespace Sylvanite.Leak.Bound
open core.slice.index

/-- The traces of the methods of a hasher. -/
abbrev HDict (H : Hasher) : Type :=
  Trace × (H.State → Slice U8 → Trace) × (H.State → U64 → Trace) × (H.State → Trace) × (H.State → Trace) ×
  (H.Reader → Slice U8 → Trace) × (U64 → Slice U64 → Slice U64 → Trace) ×
  (Array U64 4#usize → Slice (Array U64 4#usize) → Trace) ×
  (U64 → Array U64 num(digestWords)#usize → Array U64 4#usize → Array U64 4#usize → Trace) × Unit

/-- What the analysis assumes of a hasher. `sz` bounds the bytes absorbed. -/
structure HB [Wt] (H : Hasher) (d : HDict H) where
  sz : H.State → ℕ
  new : B H.new d.1 (fun r => sz r ≤ 0) ⟨32, 0, 0, 0⟩
  absorb : ∀ s x, B (H.absorb s x) (d.2.1 s x) (fun r => sz r ≤ sz s + x.val.length) ⟨x.val.length + 8, 0, 0, 0⟩
  absorb_word : ∀ s x, B (H.absorb_word s x) (d.2.2.1 s x) (fun r => sz r ≤ sz s + 8) ⟨16, 0, 0, 0⟩
  block : ∀ s, B (H.block s) (d.2.2.2.2.1 s) (fun _ => True) ⟨32, sz s, 1, sz s⟩
  finish : ∀ s, B (H.finish s) (d.2.2.2.1 s) (fun _ => True) ⟨32, sz s, 1, sz s⟩
  squeeze : ∀ r o, B (H.squeeze r o) (d.2.2.2.2.2.1 r o) (fun x => x.2.val.length = o.val.length) ⟨o.val.length + 8, 0, 0, 0⟩
  hash_block : ∀ t a b, B (H.hash_block t a b) (d.2.2.2.2.2.2.1 t a b) (fun _ => True)
    ⟨8 * a.val.length + 8 * b.val.length + 40, 8 * a.val.length + 8 * b.val.length + 8, 1, 8 * a.val.length + 8 * b.val.length + 8⟩
  hash4 : ∀ t m, B (H.hash4 t m) (d.2.2.2.2.2.2.2.1 t m) (fun _ => True)
    ⟨32 * m.val.length + 160, 8 * m.val.length + 8, 4, 32 * m.val.length + 32⟩
  block4 : ∀ t s i c, B (H.block4 t s i c) (d.2.2.2.2.2.2.2.2.1 t s i c) (fun _ => True) ⟨416, num(digestBytes + 24), 4, num(4 * digestBytes + 96)⟩

namespace PV
variable {α : Type} {R : α → Prop}
theorem alloc.vec.Vec.deref {a : alloc.vec.Vec α} (h : All R a.val) :
    All R a.deref.val ∧ a.deref.val.length = a.val.length := by simpa [Std.alloc.vec.Vec.deref] using h
theorem Array.to_slice {n} {a : Array α n} (h : All R a.val) :
    All R a.to_slice.val ∧ a.to_slice.val.length = a.val.length := by simpa [Std.Array.to_slice] using h
end PV
theorem make_all {α : Type} {R : α → Prop} {n l} (e) (h : All R l) : All R (Array.make n l e).val := by
  simpa [Std.Array.make] using h
theorem deref_len {α : Type} (a : alloc.vec.Vec α) : a.deref.val.length = a.val.length := by
  simp [Std.alloc.vec.Vec.deref]
/-- A signed counter, shifted to a natural number. -/
def ioff (x : I32) : ℕ := (x.val + 2147483648).toNat
theorem ioff_le (x : I32) : ioff x ≤ 4294967295 := by unfold ioff; scalar_tac
theorem ioff_lt {a b : I32} (h : a < b) : ioff a < ioff b := by unfold ioff; scalar_tac
theorem ioff_nlt {a b : I32} (h : ¬ a < b) : ¬ ioff a < ioff b := by unfold ioff; scalar_tac
theorem LV.HAdd.hAdd.int (a b : I32) : V (a + b) fun r =>
    ioff r = ioff a + ioff b - 2147483648 ∧ 2147483648 ≤ ioff a + ioff b := fun r h => by
  have := IScalar.add_equiv a b
  rw [h] at this; simp at this
  unfold ioff; scalar_tac
def Hole {α : Type} (P : α → Prop) : α → Prop := P
theorem le_refl' (a : ℕ) : a ≤ a := Nat.le_refl a
theorem LV.sylvanite_ct.hide_ref {α : Type} (x : α) : V (_root_.sylvanite_ct.hide_ref x) fun r => r = x :=
  fun _ h => (Result.ok_injective h).symm
theorem LV.sylvanite_ct.barrier64 (x) : V (_root_.sylvanite_ct.barrier64 x) fun r => r.val = x.val :=
  fun _ h => congrArg _ (Result.ok_injective h).symm
theorem LV.sylvanite_ct.wasm_barrier64 (x) : V (_root_.sylvanite_ct.wasm_barrier64 x) fun r => r.val = x.val :=
  fun _ h => congrArg _ (Result.ok_injective h).symm
theorem LV.Array.index_usize.ix {α : Type} {R : α → Prop} {n} {a : Array α n} (i) (h : All R a.val) :
    V (a.index_usize i) fun r => R r ∧ i.val + 1 ≤ a.val.length := fun r e => by
  refine ⟨LV.Array.index_usize i h r e, ?_⟩
  simp only [Std.Array.index_usize] at e
  split at e
  · simp at e
  · rename_i x hx; have := (List.getElem?_eq_some_iff.1 hx).1; omega
theorem div_bd {a b k l h : ℕ} (e : b = k) (h1 : l ≤ a) (h2 : a ≤ h) : l / k ≤ a / b ∧ a / b ≤ h / k :=
  e ▸ ⟨Nat.div_le_div_right h1, Nat.div_le_div_right h2⟩
def OptP {α : Type} (P : α → Prop) : Option α → Prop
  | none => True
  | some a => P a
theorem V.eq {α : Type} (v : α) : V (lift v) fun r => r = v := fun _ h => (Result.ok_injective h).symm
end Sylvanite.Leak.Bound
