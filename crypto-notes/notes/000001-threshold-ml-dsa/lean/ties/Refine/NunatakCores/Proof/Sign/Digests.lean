import Refine.SeedEngine.Proof.Keys.Pair
import Refine.NunatakCores.Statement.Sign
import Refine.NunatakCores.Proof.Sign.Base
/-! # Layer keys, MACs and digests -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof
open Refine.Mldsa (read Gives)
open Sign
set_option linter.unusedSectionVars false
variable [X : nunatak_cores.Ext]

theorem low_byte' (x : Usize) : [byte (UScalar.cast .U8 x)] = le 1 x.val := by
  rw [← le_one, UScalar.cast_val_eq, ← le_mod 1 x.val]; rfl
theorem approval_spec (key : Std.Array U8 32#usize) (names : Std.Array (Std.Array U8 64#usize) 4#usize) (a j : Usize) :
    sign.approval key names a j ⦃ r => bytes r.val = approval (bytes key.val) (bytes names.val[0]!.val) (bytes names.val[1]!.val)
      (bytes names.val[2]!.val) (bytes names.val[3]!.val) a.val j.val ⦄ := by
  unfold sign.approval
  simp only [lift, bind_tc_ok]
  refine spec_bind (Residue.at_spec names 0#usize (by simp)) fun n0 e0 => spec_bind (Residue.at_spec names 1#usize (by simp)) fun n1 e1 =>
    spec_bind (Residue.at_spec names 2#usize (by simp)) fun n2 e2 => spec_bind (Residue.at_spec names 3#usize (by simp)) fun n3 e3 => ?_
  refine spec_mono (short_spec key _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, approval, ← low_byte' a, ← low_byte' j, e0, e1, e2, e3]
  simp [joined, Rust.parts]
theorem first_spec (L : view.Limits) (g : Std.Array U8 64#usize) (k : Usize) (h : Std.Array U8 64#usize) :
    sign.first L g k h ⦃ r => bytes r.val = first (bytes g.val) k.val (bytes h.val) ⦄ := by
  unfold sign.first rule.PAD_ATTEMPT rule.PAD_MESSAGE view.Limits.holds
  refine spec_bind (shl_rule _ (by decide) (by decide)) fun _ _ => ?_
  simp only [bind_tc_ok, if_true]
  refine spec_bind (shl_rule _ (by decide) (by decide)) fun _ _ => ?_
  simp only [lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, first, ← low_byte' k]
  simp [joined, Rust.parts]
theorem next_spec (L : view.Limits) (d : Std.Array U8 64#usize) (reply : Slice U8) :
    sign.next L d reply ⦃ r => bytes r.val = next (bytes d.val) (bytes reply.val) ⦄ := by
  unfold sign.next rule.PAD_VIEW view.Limits.holds
  refine spec_bind (shl_rule _ (by decide) (by decide)) fun _ _ => ?_
  simp only [lift, bind_tc_ok, if_true]
  refine spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, next, Deal.joined_two, to_slice_val]
theorem pair_spec (k : keys.Keys) (l : Usize) (group : Slice U8) (out : Std.Array U8 32#usize) (h : Either k) (hl : l.val < k.terms.n.val) (ne : l ≠ k.me) :
    keys.Keys.pair k l (Rust.toStr "nunatak-cores/layer") (Array.make 1#usize [group]).to_slice out.to_slice
      ⦃ y => bytes (out.from_slice y).val = read (tape k l.val "nunatak-cores/layer" (bytes group.val)) 0 32 ⦄ := by
  have : k.terms.n.val ≤ 31 := h.fit.valid.2.2.1
  have : k.me.val < k.terms.n.val := h.fit.me
  have : k.pairs.val.length = k.terms.n.val := h.fit.pairs
  have lab : Label "nunatak-cores/layer" := by constructor <;> decide +kernel
  refine spec_mono (SeedEngine.Proof.pair_spec k l _ _ out.to_slice lab (by decide +kernel) (by omega) (by omega) (by omega) ne h.marks.1) fun y hy => ?_
  have ly : y.val.length = 32 := by simpa [Mldsa.read] using congrArg List.length hy
  rw [Deal.joined_one] at hy
  rw [Array.from_slice_val out y (by simpa using ly), hy]; simp
theorem layer_spec (k : keys.Keys) (group : Slice U8) (h : Either k) :
    sign.layer k group ⦃ r => keyBytes r.val = layerKeys k (bytes group.val) ⦄ := by
  unfold sign.layer
  step with alloc.vec.from_elem_spec (core.clone.CloneArray 32#usize core.clone.CloneU8) (Array.repeat 32#usize 0#u8) k.terms.n (array_clone _) as ⟨out, eo, lo⟩
  unfold sign.layer_loop
  refine index_loop _ (fun i (o : alloc.vec.Vec (Std.Array U8 32#usize)) => o.val.length = k.terms.n.val ∧ ∀ l < k.terms.n.val,
    (keyBytes o.val)[l]! = if l < i ∧ l ≠ k.me.val then read (tape k l "nunatak-cores/layer" (bytes group.val)) 0 32 else List.replicate 32 0)
    _ _ _ _ (by simp) ⟨by simpa using lo, fun l hl => by simp [keyBytes, eo, hl]; rfl⟩ ?_ ?_
  · rintro l it it' o hl e ⟨h1, h2⟩
    have hl : l.val < k.terms.n.val := by simpa [eo] using hl
    simp only [sign.layer_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    split
    · have ne : l ≠ k.me := by scalar_tac
      simp only [lift, bind_tc_ok]
      step as ⟨old, back, _, hb⟩
      simp only [Array.to_slice_mut, uncurry_apply_pair]
      refine spec_bind (pair_spec k l group old h hl ne) fun y hy => (spec_ok _).2 ⟨_, rfl, by simp [hb, h1], fun m hm => ?_⟩
      rw [hb]
      by_cases c : m = l.val
      · rw [if_pos ⟨by omega, by scalar_tac⟩, c, ← hy]; simp [keyBytes, h1, hl]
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

end Refine.NunatakCores.Proof
