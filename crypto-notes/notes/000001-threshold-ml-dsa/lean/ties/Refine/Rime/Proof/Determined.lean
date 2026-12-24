import Common.Hops.Proof.Basic
import Refine.Rime.Proof.CombineModel
import Refine.Rime.Proof.SessionBase
/-! # Public values leave one value of the picks -/
noncomputable section
namespace Rime.Tie
variable [Form]
open Classical Aeneas Aeneas.Std Rust rime Rime.Encoding
open Common hiding fixed

omit [Form] in
theorem w1Encode_inj {u v : Vec 6 (ZMod 16)} (h : w1Encode u = w1Encode v) : u = v := funext fun i => by
  have e (w : Vec 6 (ZMod 16)) := field_bitPack (n := 192) (b := 4) (by norm_num) (fun i => (w i).val) (fun i => ZMod.val_lt (w i)) i
  rewrite [w1Encode_form, w1Encode_form] at h
  exact ZMod.val_injective 16 ((e u).symm.trans ((congrArg (fun b => (streamOf b).field 0 4 i.val) h).trans (e v)))
omit [Form] in
theorem poly_ext {a b : Poly} (h : ∀ k < 256, co1 a k = co1 b k) : a = b := Std.Array.ext a b (List.ext_getElem (by simp) fun k h1 h2 => by
  have := h k (by simpa using h1)
  simp only [co1, getElem!_pos, h1, h2] at this
  exact IScalar.eq_of_val_eq this)
omit [Form] in
theorem pick_same {x x' : rime.steer.Pick} {C mu y} (a : IsPick x C mu y) (b : IsPick x' C mu y) : x = x' := by
  obtain ⟨l, j, e, p⟩ := a.w1
  obtain ⟨l', j', e', p'⟩ := b.w1
  have w : C.w1 j = C.w1 j' := w1Encode_inj (List.append_cancel_left (p.symm.trans p'))
  have h1 : x.shift = x'.shift := UScalar.eq_of_val_eq (a.shift.trans b.shift.symm)
  have h2 : x.w1 = x'.w1 := alloc.vec.Vec.ext _ _ (List.ext_getElem (l.trans l'.symm) fun m h1 h2 => poly_ext fun k hk => by
    have := (e ⟨256 * m + k, by omega⟩).trans (w ▸ (e' ⟨256 * m + k, by omega⟩).symm)
    simpa only [coef, show (256 * m + k) / 256 = m by omega, show (256 * m + k) % 256 = k by omega, getElem!_pos, h1, h2] using this)
  have h3 : x.ctilde = x'.ctilde := alloc.vec.Vec.ext _ _ (Rust.bytes_injective (a.ctilde.1.trans b.ctilde.1.symm))
  have h4 : x.c = x'.c := poly_ext fun k hk => congrFun (a.c.1.trans b.c.1.symm) ⟨k, hk⟩
  cases x; cases x'; simp_all
theorem determined : Determined := by
  intro φ ρ κ O g z pad
  have eight {β : Type} (F : Fin 8 → Bytes) (m : Fin 8 → Out → β) :
      Law.Calls (fun _ => true) (each 8 fun j => m j <$> hf (φ := φ) (κ := κ) (F j)) 8 :=
    Hop.calls_each (n := 1) fun j => Hop.calls_add (m := 0) (Hop.calls_one _) fun _ => Hop.calls_pure _
  refine ⟨?_, (Nat.mul_comm 16 ρ.K) ▸ Hop.calls_each (n := 16) fun k => Hop.calls_add (n := 8) (m := 8) (eight _ _) fun _ =>
    Hop.calls_add (n := 8) (m := 0) (eight _ _) fun _ => Hop.calls_pure _⟩
  intro c c' want ⟨a1, a2, a3, a4, a5, a6⟩ ⟨b1, b2, b3, b4, b5, b6⟩
  have h1 : c.gid = c'.gid := Std.Array.ext _ _ (Rust.bytes_injective (by
    rw [← bytes_fixed _ c.gid.property, ← bytes_fixed _ c'.gid.property]; exact congrArg B.bytes (a1.trans b1.symm)))
  have h2 : c.mu = c'.mu := Std.Array.ext _ _ (Rust.bytes_injective (a2.trans b2.symm))
  have h3 : c.cms = c'.cms := alloc.vec.Vec.ext _ _ (Rust.bytes_injective (a3.trans b3.symm))
  have h4 : c.sum = c'.sum := alloc.vec.Vec.ext _ _ (Rust.bytes_injective (a4.trans b4.symm))
  have h5 : c.all = c'.all := alloc.vec.Vec.ext _ _ (List.ext_getElem (a5.trans b5.symm) fun k h1 h2 => by
    have u := a6 ⟨k, a5 ▸ h1⟩
    have v := b6 ⟨k, a5 ▸ h1⟩
    simp only [getElem!_pos, h1, h2] at u v
    generalize c.all.val[k] = p at u
    generalize c'.all.val[k] = p' at v
    generalize cut want _ _ = y at u v
    cases u <;> cases v
    · exact congrArg some (pick_same ‹_› ‹_›)
    · rfl)
  cases c; cases c'; simp_all
end Rime.Tie
