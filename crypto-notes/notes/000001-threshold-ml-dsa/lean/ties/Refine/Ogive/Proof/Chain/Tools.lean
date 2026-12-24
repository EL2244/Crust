import Refine.Ogive.Abs
import Refine.Ogive.Statement.Chain
import Refine.Rime.Proof.Base
import Rust.Std.Spec
/-! # Masks, windows and single bits of a string -/
noncomputable section
namespace Refine.Ogive.Chain
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed
open Rime.Tie (fill_list slice_index array_index vec_index ext_get)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
scoped instance : Rime.Tie.Form := { mode := .plain }
variable [X : ogive.Ext]

omit X in
theorem uadd (x y : Usize) (h : x.val + y.val < 2 ^ 32) : x + y ⦃ z => z.val = x.val + y.val ⦄ := by
  have := usize_big
  step as ⟨z, hz⟩
  exact hz
omit X in
theorem umul (x y : Usize) (h : x.val * y.val < 2 ^ 32) : x * y ⦃ z => z.val = x.val * y.val ⦄ := by
  have := usize_big
  step as ⟨z, hz⟩
  exact hz
omit X in
theorem urem8 (x : Usize) : x % 8#usize ⦃ z => z.val = x.val % 8 ⦄ := by
  step as ⟨z, hz⟩
  exact hz
omit X in
theorem udiv8 (x : Usize) : x / 8#usize ⦃ z => z.val = x.val / 8 ⦄ := by
  step as ⟨z, hz⟩
  exact hz
theorem spread_spec (b : U8) {c : Prop} [Decidable c] (h : b.val = if c then 1 else 0) : chain.spread b ⦃ m => Mask m c ⦄ := by
  unfold chain.spread core.num.U8.wrapping_neg
  simp only [bind_tc_ok]
  refine spec_mono (core.hint.black_box_spec _) fun m hm => ?_
  subst hm
  refine Mask.of_val ?_
  show (-b.bv).toNat = _
  rw [BitVec.toNat_neg]
  have : b.bv.toNat = b.val := rfl
  rw [this, h]; split_ifs <;> rfl
theorem choose_spec (m : U8) {c : Prop} [Decidable c] (hm : Mask m c) (x out : Slice U8) (h : x.val.length = out.val.length) :
    chain.choose m x out ⦃ r => r.val = if c then x.val else out.val ⦄ := by
  unfold chain.choose chain.choose_loop
  refine spec_mono (fill_list (·.val) _ (fun j (u : U8) => u = if c then x.val[j]! else out.val[j]!) _ _ out (by simp)
    (by simp) ?_ ?_) ?_
  · intro i it it' s _ hi e hl _ h2
    unfold chain.choose_loop.body
    simp only [e, bind_tc_ok, lift]
    have hi' : i.val < out.val.length := by simpa using hi
    refine spec_bind (slice_index s i (by omega)) fun a ha => spec_bind (slice_index x i (by omega)) fun b hb =>
      spec_bind (slice_index s i (by omega)) fun a' ha' => ?_
    refine spec_bind (Slice.update_spec s i _ (by simp only [Slice.length]; omega)) fun s' hs' => (spec_ok _).2 ?_
    refine ⟨_, a' ^^^ (m &&& (a ^^^ b)), ?_, by rw [hs']; simp, rfl⟩
    have e : m &&& (a ^^^ b) = (a ^^^ b) &&& m := ueq (BitVec.and_comm ..)
    rw [ha', ← ha, e, hm.swap_left, hb, ha, h2 _ (.inr le_rfl)]
  · intro it it' s e
    unfold chain.choose_loop.body
    simp [e]
  · rintro r ⟨hl, h1, -⟩
    refine ext_get (by split_ifs <;> omega) fun j hj => ?_
    rw [h1 j (by simp) (by simpa [hl] using hj)]; split_ifs <;> rfl
omit X in
/-- A window a..e of a vector, to write. -/
theorem window (v : alloc.vec.Vec U8) (a e : Usize) (h : a.val ≤ e.val) (he : e.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) v { start := a, «end» := e } ⦃ s back =>
      s.val = (v.val.drop a.val).take (e.val - a.val) ∧
      ∀ s' : Slice U8, s'.val.length = e.val - a.val → (back s').val = v.val.take a.val ++ s'.val ++ v.val.drop e.val ⦄ := by
  unfold alloc.vec.Vec.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, e⟩ v.slice (by scalar_tac) he) ?_
  rintro ⟨s, back⟩ ⟨h1, -, h3⟩
  refine (spec_ok _).2 ⟨by rw [h1, List.slice]; rfl, fun s' hs => ?_⟩
  show (back s').val = _
  rw [h3, Slice.setSlice!_val]
  have : v.slice.val = v.val := rfl
  simp only [List.setSlice!, this, hs]
  rw [Nat.min_eq_left (by omega), ← hs, List.take_length, hs, show a.val + (e.val - a.val) = e.val by omega]
omit X in
theorem put_length {out x : Bytes} {a : ℕ} (h : a + x.length ≤ out.length) : (put out a x).length = out.length := by
  simp [put]; omega
omit X in
@[simp] theorem putBit_length (out : Bytes) (e v) : (putBit out e v).length = out.length := by simp [putBit]
omit X in
/-- What a choice under a mask leaves in a window. -/
theorem chosen {v x w : List U8} {a e : ℕ} {c : Prop} [Decidable c] (h : a ≤ e) (he : e ≤ v.length) (hx : x.length = e - a)
    (hw : w = v.take a ++ (if c then x else (v.drop a).take (e - a)) ++ v.drop e) :
    bytes w = if c then put (bytes v) a (bytes x) else bytes v := by
  subst hw
  split_ifs
  · simp only [put, bytes_append, bytes_take, bytes_drop, bytes_length, hx, show a + (e - a) = e by omega]
  · congr 1
    rw [List.append_assoc, show v.drop e = (v.drop a).drop (e - a) by rw [List.drop_drop]; congr 1; omega, List.take_append_drop,
      List.take_append_drop]
omit X in
theorem bit_cases : ∀ (o : Fin 256) (j : Fin 8) (v : Fin 2),
    o.val ^^^ ((255 &&& 2 ^ j.val) &&& (o.val ^^^ v.val * 2 ^ j.val)) =
      if o.val.testBit j.val = decide (v.val = 1) then o.val else (o.val ^^^ 2 ^ j.val) % 256 := by decide +kernel
omit X in
theorem low_cases : ∀ (p : Fin 256) (b : Bool), (p.val ^^^ b.toNat) &&& 1 = (b ^^ p.val.testBit 0).toNat := by decide +kernel
omit X in
theorem sent_cases : ∀ (u w : Fin 9), (u.val + (256 - w.val)) % 256 / 2 ^ 7 = if u.val < w.val then 1 else 0 := by decide
omit X in
theorem here_cases : ∀ (u t : Fin 9), ((u.val ^^^ t.val) + (256 - 1)) % 256 / 2 ^ 7 = if u.val = t.val then 1 else 0 := by decide
omit X in
theorem modify_bytes (v : List U8) (i : ℕ) (h : i < v.length) (y : U8) (f : Fin 256 → Fin 256) (e : byte y = f (byte v[i]!)) :
    bytes (v.set i y) = (bytes v).modify i f := by
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp only [bytes, List.getElem_map, List.getElem_set, List.getElem_modify]
  split_ifs with c
  · subst c; rw [e, getElem!_pos v i h]
  · rfl
end Refine.Ogive.Chain
