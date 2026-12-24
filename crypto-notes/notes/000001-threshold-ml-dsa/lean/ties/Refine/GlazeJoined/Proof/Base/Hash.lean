import Refine.GlazeJoined.Proof.Defs
import Rust.GlazeJoinedSign.Funs.Wire
import Refine.Glaze.Proof.Draw.Hashes
import Refine.GlazeProof.Proof.HashSponge
/-! # Hashes on the wire, and what the toss gives -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze (Named draw_new_spec fill_spec two_bytes eight_bytes back_val draws drawF)
attribute [local irreducible] Glaze.Runs

theorem named (l : String) (h : l ∈ ["glaze-joined/sum-leaf", "glaze-joined/bound", "glaze-joined/pad-commit", "glaze-joined/cell-pad", "glaze-joined/shifts",
    "glaze-joined/tie", "glaze-joined/link", "glaze-joined/fix", "glaze-joined/hedge", "glaze-joined/commit", "glaze-joined/score", "glaze-joined/content",
    "glaze-joined/statement", "glaze-joined/label", "glaze-joined/mask", "glaze-joined/list", "glaze-joined/pads", "glaze-joined/toss",
    "glaze-joined/toss-commit", "glaze-joined/key-statement", "glaze-joined/pool-task", "glaze-joined/engine-crs", "glaze-joined/engine-pair",
    "glaze-joined/pool-coins", "glaze-joined/entry", "glaze-joined/deal", "glaze-joined/deal-list"]) : Named (Rust.toStr l) l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
theorem le_mod (n k : ℕ) : le n (k % 256 ^ n) = le n k := by
  induction n generalizing k with
  | zero => simp [le]
  | succ n ih =>
    rw [le_succ, le_succ, pow_succ', Nat.mod_mul_right_div_self, ih]
    congr 1
    exact Fin.ext (Nat.mod_mul_right_mod _ _ _)
theorem four_bytes (x : Usize) : bytes (core.num.U32.to_le_bytes (UScalar.cast .U32 x)).val = le 4 x.val := by
  rw [u32_to_le, UScalar.cast_val_eq, ← le_mod 4 x.val]; rfl
theorem context_cast (sid : Bytes) (i : ℕ) (b : Usize) : context sid i (UScalar.cast .U32 b).val = context sid i b.val := by
  rw [context, context, UScalar.cast_val_eq, ← le_mod 4 b.val]; rfl
theorem wire_digest_spec {s l} (h : Named s l) (x : Slice (Slice U8)) (hx : ∀ b ∈ x.val, b.length < 2 ^ 61) :
    wire.digest s x ⦃ r => bytes r.val = digest cshake l (parts x.val) ⦄ := by
  unfold wire.digest
  step with draw_new_spec h x hx as ⟨d, hd⟩
  step as ⟨t, back, ht, hback⟩
  have l64 : t.length = 64 := by simp [Slice.length, ht]
  step with fill_spec d t hd as ⟨d', y, g1, g2, g3⟩
  rw [hback, back_val (N := 64#usize) _ y (g1.trans l64), g2, l64]; rfl
theorem head_spec (sid : Digest) (b : Usize) : wire.head sid b ⦃ r => text r = head (bytes sid.val) b.val ∧ r.length = 12 ⦄ := by
  have := usize_big
  unfold wire.head
  step as ⟨s, s1, s2⟩
  step as ⟨o, ho⟩
  simp only [lift, bind_tc_ok]
  step as ⟨r, hr⟩
  have e : text r = head (bytes sid.val) b.val := by
    rw [text, hr, bytes_append, to_slice_val, four_bytes, ho, s1, head, ← bytes_take]; simp [List.slice]
  exact ⟨e, by simpa [text, head] using congrArg List.length e⟩
theorem set_after {α : Type} (x z y : List α) (n : ℕ) (hn : x.length = n) (h : y.length ≤ z.length) :
    (x ++ z).setSlice! n y = x ++ y ++ z.drop y.length := by
  subst hn
  simp [List.setSlice!, Nat.min_eq_left h, List.drop_append]
theorem context_spec (sid : Digest) (p : Usize) (b : U32) : toss.context sid p b ⦃ r => bytes r.val = context (bytes sid.val) p.val b.val ⦄ := by
  unfold toss.context
  step*
  have l1 : a.val.length = 2 := by simp
  have l2 : a1.val.length = 4 := by simp
  have e1 : (index_mut_back s2).val = sid.val ++ List.replicate 6 0#u8 := by
    rw [s_post2, s2_post, s1_post, to_slice_val, Glaze.Argument.setSlice_zero _ _ (by simp)]; simp
  have e2 : (index_mut_back1 s5).val = sid.val ++ a.val ++ List.replicate 4 0#u8 := by
    rw [s3_post2, e1, s5_post, s4_post, to_slice_val, set_after _ _ _ _ (by simp) (by simp), l1]; rfl
  rw [s6_post2, e2, s8_post, s7_post, to_slice_val, set_after _ _ _ _ (by simp) (by simp), l2, context, bytes_append, bytes_append, bytes_append, a_post,
    a1_post, Glaze.Argument.le2, Glaze.Argument.le4, i_post, UScalar.cast_val_eq, two, ← le_mod 2 p.val]
  simp
theorem pad_commit_spec (c s : Slice U8) (h : c.length < 2 ^ 32 ∧ s.length < 2 ^ 32) :
    wire.pad_commit c s ⦃ r => bytes r.val = padCommit cshake (bytes c.val) (bytes s.val) ⦄ := by
  unfold wire.pad_commit
  simp only [lift, bind_tc_ok]
  refine spec_mono (wire_digest_spec (named _ (by simp)) _ (by simp; scalar_tac)) fun r hr => ?_
  simpa [parts, padCommit] using hr
theorem sum_leaf_spec (sid : Digest) (b k : Usize) (x : Slice U8) (h : x.length < 2 ^ 32) :
    wire.sum_leaf sid b k x ⦃ r => bytes r.val = sumLeaf cshake (bytes sid.val) b.val k.val (bytes x.val) ⦄ := by
  unfold wire.sum_leaf
  simp only [lift, bind_tc_ok]
  refine spec_mono (wire_digest_spec (named _ (by simp)) _ (by simp; scalar_tac)) fun r hr => ?_
  simpa [parts, sumLeaf, two_bytes, four_bytes] using hr
theorem sum_node_spec (a b : Digest) : wire.sum_node a b ⦃ r => bytes r.val = sumNode cshake (bytes a.val) (bytes b.val) ⦄ := by
  unfold wire.sum_node
  simp only [lift, bind_tc_ok]
  refine spec_bind (Glaze.Argument.labelled_after _ "glaze-joined/sum-tree" (by rw [to_slice_val]; decide) (by decide) (by simp)) fun x hx => ?_
  step with Mldsa.with_spec x _ hx.2 as ⟨x1, h1⟩
  step with Mldsa.with_spec x1 _ h1 as ⟨x2, h2⟩
  refine spec_mono (Mldsa.digest64_spec x2 h2) fun r hr => ?_
  rw [hr, List.append_nil, List.append_assoc, Mldsa.labelled_eq _ _ hx.1, to_slice_val, to_slice_val]; rfl
theorem bound_spec (cms : Slice Digest) (root : Digest) : wire.bound cms root ⦃ r => bytes r.val = bound cshake (strs cms.val) (bytes root.val) ⦄ := by
  unfold wire.bound
  simp only [lift, bind_tc_ok]
  refine spec_bind (Glaze.fed_labelled "glaze-joined/pads-listed" _ (by rw [to_slice_val]; decide) (by decide) (by decide)) fun x hx => ?_
  refine spec_bind (Pₘ := fun y => Glaze.Fed y "glaze-joined/pads-listed" (strs cms.val)) ?_ fun y hy => ?_
  · unfold wire.bound_loop
    refine index_loop _ (fun k y => Glaze.Fed y "glaze-joined/pads-listed" (strs (cms.val.take k))) _ _ _ _ (by simp) (by simpa [strs] using hx) ?_ ?_
    · intro i it it' y hi e hy
      have hi : i.val < cms.val.length := by simpa using hi
      simp only [wire.bound_loop.body, e, lift, bind_tc_ok]
      step as ⟨a, ha⟩
      step with Glaze.fed_array hy a (by simp) as ⟨z, hz⟩
      exact ⟨_, rfl, by rw [List.take_succ_eq_append_getElem hi, strs, List.map_append, ← ha]; exact hz⟩
    · intro it it' y e hy
      simp only [wire.bound_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, by simpa using hy⟩
  · step with Glaze.fed_digest hy as ⟨a, ha⟩
    refine spec_mono (wire_digest_spec (named _ (by simp)) _ (by simp)) fun r hr => ?_
    simpa [parts, bound, ha] using hr
theorem read_get (f : Flow) (i n j : ℕ) (h : j < (read f i n).length) : (read f i n)[j] = f (i + j) := by simp [Mldsa.read]
theorem cell_pad_spec (w64 : Words64) (c s : Slice U8) (h : c.length < 2 ^ 32 ∧ s.length < 2 ^ 32) (k n : Usize) (hn : n.val < 2 ^ 32) (w : U32)
    (hw : w.val = 11) : wire.cell_pad c s k n w ⦃ r => nats r.val = cellPad cshake (bytes c.val) (bytes s.val) k.val n.val ⦄ := by
  have big := w64.max
  unfold wire.cell_pad
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new, alloc.vec.Vec.deref_mut]
  refine spec_bind (draw_new_spec (named _ (by simp)) _ (by simp; scalar_tac)) fun d hd => ?_
  simp only [parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val, two_bytes] at hd
  step as ⟨m, hm⟩
  step as ⟨v, hv⟩
  rw [cellPad]
  generalize stream cshake "glaze-joined/cell-pad" _ = f at hd ⊢
  step with fill_spec d _ hd as ⟨d', y, g1, g2, g3⟩
  have lv : v.slice.length = 2 * n.val := by rw [← hm]; show v.val.length = _; rw [hv]; simp
  rw [lv] at g1 g2
  have get (j : ℕ) (hj : j < y.val.length) : byte y.val[j] = f j := by
    have := congrArg (·[j]?) g2
    simp only [bytes, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some] at this
    rwa [List.getElem?_eq_getElem (by simp [Mldsa.read]; scalar_tac), read_get, Nat.zero_add, Option.some.injEq] at this
  unfold wire.cell_pad_loop
  refine index_loop _ (fun j out => nats out.val = (List.range j).map fun x => number (read f (2 * x) 2) % 2 ^ 11) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · intro j it it' out hj e h2
    have lo : out.val.length = j.val := by simpa using congrArg List.length h2
    have : 2 * j.val + 1 < y.val.length := by scalar_tac
    have ly : (⟨y⟩ : alloc.vec.Vec U8).val.length = y.val.length := rfl
    generalize hz : (⟨y⟩ : alloc.vec.Vec U8) = z at ly ⊢
    have zy : z.val = y.val := by rw [← hz]; rfl
    simp only [wire.cell_pad_loop.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift]
    step as ⟨i1, e1⟩; step as ⟨a, ha⟩; step as ⟨i3, e3⟩; step as ⟨i4, e4⟩; step as ⟨b, hb⟩
    step as ⟨m, hm'⟩
    have vm : m.val = 2 ^ 11 := by rw [hm', hw]; simp [U16.size, U16.numBits]
    step as ⟨m1, hm1⟩
    step as ⟨o, ho⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.range_succ, List.map_append, ← h2, ho, nats_append, List.map_singleton]
    congr 1
    simp only [nats, List.map_singleton]
    rw [Scalar.and_low (k := 11) (by omega), u16_from_le]
    have ea : byte a = f (2 * j.val) := by rw [ha, ← get _ (by omega)]; simp only [e1, zy]
    have eb : byte b = f (2 * j.val + 1) := by rw [hb, ← get _ (by omega)]; simp only [e4, e3, zy]
    simp [Array.make, Mldsa.read, List.ofFn_succ, ea, eb]
  · intro it it' out e h2
    simp only [wire.cell_pad_loop.body, e, bind_tc_ok]
    exact ⟨out, rfl, h2⟩
theorem shifts_spec (seed : Digest) (i a : Usize) : toss.shifts seed i a ⦃ r =>
    (r.val[0]!.val, r.val[1]!.val) = shifts cshake (bytes seed.val) i.val a.val ∧ r.val[0]!.val < 32 ∧ r.val[1]!.val < 32 ⦄ := by
  unfold toss.shifts
  simp only [lift, bind_tc_ok]
  refine spec_bind (draw_new_spec (named _ (by simp)) _ (by simp)) fun d hd => ?_
  simp only [parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val, two_bytes, four_bytes] at hd
  rw [shifts]
  generalize stream cshake "glaze-joined/shifts" _ = f at hd ⊢
  simp only [Array.to_slice_mut]
  step with fill_spec d _ hd as ⟨d', y, g1, g2, g3⟩
  have l2 : y.val.length = 2 := by simpa using g1
  have e (j : ℕ) (hj : j < 2) : (y.val[j]'(by omega)).val = (f j).val := by
    have := congrArg (·[j]?) g2
    simp only [bytes, List.getElem?_map, List.getElem?_eq_getElem (show j < y.val.length by omega), Option.map_some] at this
    rw [List.getElem?_eq_getElem (by simp [Mldsa.read]; omega), read_get, Nat.zero_add, Option.some.injEq] at this
    rw [← this]; rfl
  step as ⟨x0, e0⟩
  step as ⟨x1, e1⟩
  simp only [back_val (N := 2#usize) _ y l2] at e0 e1
  have a0 : (x0 &&& 31#u8).val = (f 0).val % 32 := by rw [Scalar.and_low (k := 5) rfl, e0, e 0 (by omega)]; rfl
  have a1 : (x1 &&& 31#u8).val = (f 1).val % 32 := by rw [Scalar.and_low (k := 5) rfl, e1, e 1 (by omega)]; rfl
  simp only [Array.make, Array.from_val, List.getElem!_cons_zero, List.getElem!_cons_succ, a0, a1]
  simp only [true_and]; omega

end Refine.GlazeJoined
