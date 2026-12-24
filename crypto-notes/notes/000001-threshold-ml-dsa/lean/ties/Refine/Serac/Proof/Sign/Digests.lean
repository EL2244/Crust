import Refine.Serac.Proof.Sign.Base
import Refine.NunatakCores.Proof.Sign.Digests
/-! # Layer keys and digests -/
noncomputable section
namespace Refine.Serac.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine serac Refine.SeedEngine Refine.SeedEngine.Proof Fips204
open Refine.SeedEngine.Batch (listed)
open Refine.NunatakCores (Pads keyBytes shifted IsPair block deg slotE slotOf slotF byPlace)
open Refine.NunatakCores.Proof.Sign hiding pads Ready others_lt others_spec pads_spec padQ shift_spec terms_spec opened_spec add_planes_spec plane_spec digits_spec wbit zero_loop packed_spec core_val
open Common (Bytes)
open Refine.Mldsa (read rq Gives AllRed vq)
set_option linter.unusedSectionVars false
variable [X : serac.Ext]
open Refine.NunatakCores.Proof (low_byte')

theorem first_spec (L : view.Limits) (g : Std.Array U8 64#usize) (k : Usize) (h : Std.Array U8 64#usize) :
    sign.first L g k h ⦃ r => bytes r.val = first (bytes g.val) k.val (bytes h.val) ⦄ := by
  unfold sign.first rule.MESSAGE
  simp only [lift, bind_tc_ok]
  refine spec_bind (shl_rule _ (by decide) (by decide)) fun _ _ => ?_
  simp only [holds_eq, bind_tc_ok, if_true]
  refine spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, first, ← low_byte' k]
  simp [joined, Rust.parts]
theorem next_spec (L : view.Limits) (d : Std.Array U8 64#usize) (reply : Slice U8) :
    sign.next L d reply ⦃ r => bytes r.val = next (bytes d.val) (bytes reply.val) ⦄ := by
  unfold sign.next rule.VIEW
  simp only [lift, bind_tc_ok]
  refine spec_bind (shl_rule _ (by decide) (by decide)) fun _ _ => ?_
  simp only [holds_eq, bind_tc_ok, if_true]
  step as ⟨n, en⟩
  step as ⟨s, es, _⟩
  refine spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, next, Deal.joined_two, to_slice_val, es, en]
  simp [List.slice]
theorem named_spec (L : view.Limits) (d : Std.Array U8 64#usize) (κ : order.Name) :
    sign.named L d κ ⦃ r => bytes r.val = withKit (bytes d.val) (nameId κ) ⦄ := by
  unfold sign.named rule.KIT_NAME
  simp only [lift, bind_tc_ok]
  refine spec_bind (shl_rule _ (by decide) (by decide)) fun _ _ => ?_
  simp only [holds_eq, bind_tc_ok, if_true]
  refine spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, withKit, joined_three, to_slice_val, to_slice_val, to_slice_val, u16_to_le, UScalar.cast_val_eq, nameId, ← le_mod 2 κ.index.val]
  rfl
theorem pair_spec (k : keys.Keys) (l : Usize) (kid : Slice U8) (out : Std.Array U8 32#usize) (h : Either k) (hl : l.val < k.terms.n.val) (ne : l ≠ k.me) :
    keys.Keys.pair k l (Rust.toStr "serac/layer") (Array.make 1#usize [kid]).to_slice out.to_slice
      ⦃ y => bytes (out.from_slice y).val = read (tape k l.val "serac/layer" (bytes kid.val)) 0 32 ⦄ := by
  have : k.terms.n.val ≤ 31 := h.fit.valid.2.2.1
  have : k.me.val < k.terms.n.val := h.fit.me
  have : k.pairs.val.length = k.terms.n.val := h.fit.pairs
  have lab : Label "serac/layer" := by constructor <;> decide +kernel
  refine spec_mono (SeedEngine.Proof.pair_spec k l _ _ out.to_slice lab (by decide +kernel) (by omega) (by omega) (by omega) ne h.marks.1) fun y hy => ?_
  have ly : y.val.length = 32 := by simpa [Mldsa.read] using congrArg List.length hy
  rw [Deal.joined_one] at hy
  rw [Array.from_slice_val out y (by simpa using ly), hy]; simp
theorem layer_spec (k : keys.Keys) (kid : Std.Array U8 64#usize) (h : Either k) :
    sign.layer k kid ⦃ r => keyBytes r.val = layerKeys k (bytes kid.val) ⦄ := by
  unfold sign.layer
  step with alloc.vec.from_elem_spec (core.clone.CloneArray 32#usize core.clone.CloneU8) (Array.repeat 32#usize 0#u8) k.terms.n (array_clone _) as ⟨out, eo, lo⟩
  unfold sign.layer_loop
  refine index_loop _ (fun i (o : alloc.vec.Vec (Std.Array U8 32#usize)) => o.val.length = k.terms.n.val ∧ ∀ l < k.terms.n.val,
    (keyBytes o.val)[l]! = if l < i ∧ l ≠ k.me.val then read (tape k l "serac/layer" (bytes kid.val)) 0 32 else List.replicate 32 0)
    _ _ _ _ (by simp) ⟨by simpa using lo, fun l hl => by simp [keyBytes, eo, hl]; rfl⟩ ?_ ?_
  · rintro l it it' o hl e ⟨h1, h2⟩
    have hl : l.val < k.terms.n.val := by simpa [eo] using hl
    simp only [sign.layer_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    split
    · have ne : l ≠ k.me := by scalar_tac
      simp only [lift, bind_tc_ok]
      step as ⟨old, back, _, hb⟩
      simp only [Array.to_slice_mut, uncurry_apply_pair]
      refine spec_bind (pair_spec k l kid.to_slice old h hl ne) fun y hy => (spec_ok _).2 ⟨_, rfl, by simp [hb, h1], fun m hm => ?_⟩
      rw [hb]
      by_cases c : m = l.val
      · rw [if_pos ⟨by omega, by scalar_tac⟩, c, ← to_slice_val kid, ← hy]; simp [keyBytes, h1, hl]
      · have := h2 m hm
        rw [if_congr (show m < l.val + 1 ∧ m ≠ k.me.val ↔ m < l.val ∧ m ≠ k.me.val by omega) rfl rfl, ← this]
        simp [keyBytes, List.getElem?_set_ne (Ne.symm c)]
    · have : l.val = k.me.val := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, h1, fun m hm => ?_⟩
      rw [h2 m hm]; exact if_congr (by omega) rfl rfl
  · rintro it it' o e ⟨h1, h2⟩
    simp only [sign.layer_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [keyBytes, layerKeys, h1]) fun l a b => ?_⟩
    have hl : l < k.terms.n.val := by simpa [layerKeys] using b
    rw [← getElem!_pos (keyBytes o.val) l a, h2 l hl]
    simp only [layerKeys, List.getElem_map, List.getElem_range]
    by_cases c : l = k.me.val <;> simp [c, eo, hl]

end Refine.Serac.Proof.Sign
