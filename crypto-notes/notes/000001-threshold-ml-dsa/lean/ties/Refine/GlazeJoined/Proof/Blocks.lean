import Refine.GlazeJoined.Proof.Wire
import Refine.Glaze.Proof.Parts.Latent
import Refine.Glaze.Proof.Link.Wipe
/-! # What List fixes for a block -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
attribute [local irreducible] Glaze.Runs

theorem fixed_runs (_ : Words64) (c : Slice U8) (hc : c.length < 2 ^ 32) (seed : Bytes32) (a : Usize) :
    Runs (blocks.fixed c seed a) (fixing cshake (bytes c.val) (bytes seed.val) a.val) fun r y => Glaze.fixedOf r = y ∧ Glaze.ranges.fixed y := by
  unfold blocks.fixed
  simp only [lift, bind_tc_ok]
  refine Runs.step (spec_mono (Glaze.draw_new_spec (named _ (by simp)) _ (by simp; scalar_tac)) fun d hd => ?_)
  simp only [parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val, Glaze.eight_bytes] at hd
  exact Runs.map (Glaze.fixes.1 d _ 0 hd) fun r y e h => (spec_ok _).2 ⟨h.1, (Glaze.fixes.2 _ _ y e).1⟩
/-- The direction itself is not read, so it may have been wiped. -/
theorem pre_spec (x : glaze.latent.Fixed) (hx : x.a.length = 257 ∧ (∀ v ∈ x.a.val, |v.val| < 2 ^ 31) ∧ x.j.val < 32 ∧ x.j2.val < 32) (e : Slice Fp)
    (mu : Slice Fours) (a : Usize) (ha : 4 * (a.val / 4) + 4 ≤ e.length ∧ a.val / 4 < mu.length) (hw : Words (e.val ++ mu.val.flatMap (·.val))) :
    blocks.pre x e mu a ⦃ r => leafOf r = leafAt (Glaze.fixedOf x) (e.val.map fp) (mu.val.map fourOf) a.val ∧ LeafOk r ⦄ := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have h1 : x.a.val.length = 257 := h1
  have loop : blocks.pre_loop ⟨0#usize, 257#usize⟩ x (Array.repeat 257#usize 0#i32) ⦃ r => r.1 = x ∧ ints r.2.val = ints x.a.val ⦄ := by
    unfold blocks.pre_loop
    refine index_loop _ (fun k (v : Std.Array I32 257#usize) => ints (v.val.take k) = ints (x.a.val.take k)) _ _ _ _ (by simp) (by simp [ints]) ?_ ?_
    · intro t it it' v ht g hv
      have ht : t.val < 257 := ht
      simp only [blocks.pre_loop.body, g, bind_tc_ok]
      step as ⟨y, ey⟩; step as ⟨z, ez⟩; step as ⟨w, ew⟩
      have b := h2 y (ey ▸ List.getElem_mem _)
      rw [abs_lt] at b
      have ez' : z.val = y.val := by rw [ez, IScalar.cast_val_eq, Int.bmod_def]; simp only [IScalarTy.I32_numBits_eq, IScalarTy.I64_numBits_eq, show min 32 64 = 32 from rfl]; split_ifs <;> omega
      refine ⟨_, rfl, ?_⟩
      rw [ew, Array.set_val_eq, List.take_add_one, List.take_set_of_le le_rfl, List.getElem?_set_self (by simpa using ht),
        List.take_succ_eq_append_getElem (by omega), ← ey]
      simp only [ints, List.map_append] at hv ⊢
      rw [hv]; simp [ez']
    · intro it it' v g hv
      simp only [blocks.pre_loop.body, g, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, by rwa [List.take_of_length_le (by simp), List.take_of_length_le (by simp [h1])] at hv⟩
  unfold blocks.pre
  step with loop as ⟨f, v, hf, hv⟩
  subst hf
  step as ⟨g, eg⟩
  step as ⟨i0, e0⟩; step as ⟨a0, b0⟩; step as ⟨i1, e1⟩; step as ⟨j1, f1⟩; step as ⟨a1, b1⟩; step as ⟨i2, e2⟩; step as ⟨j2, f2⟩; step as ⟨a2, b2⟩
  step as ⟨i3, e3⟩; step as ⟨j3, f3⟩; step as ⟨a3, b3⟩
  step as ⟨u, eu⟩; step as ⟨u', eu'⟩; step as ⟨m, em⟩
  have c (i : ℕ) (hi : i < e.val.length) : Canon e.val[i] := hw _ (List.mem_append_left _ (List.getElem_mem hi))
  have at' (k i : ℕ) (hi : i < e.val.length) (z : i = 4 * (a.val / 4) + k) : ((e.val.map fp).drop (4 * (a.val / 4)))[k]! = fp e.val[i] := by
    subst z; rw [getElem!_pos _ _ (by simp; omega)]; simp
  refine ⟨?_, fun w hw' => (List.mem_append.1 hw').elim (fun k => ?_) fun k => hw w (List.mem_append_right _ (List.mem_flatMap.2 ⟨m, em ▸ List.getElem_mem _, k⟩))⟩
  · simp only [leafOf, leafAt, Glaze.fixedOf, hv, Leaf.mk.injEq, true_and, Array.make, Array.from_val, List.getElem!_cons_zero, List.getElem!_cons_succ]
    refine ⟨by rw [show u.val = f.j.val by scalar_tac, show u'.val = f.j2.val by scalar_tac], funext fun k => ?_, by rw [Base.map_at _ _ _ ha.2, em]; simp only [eg]⟩
    fin_cases k
    · exact (b0 ▸ at' 0 _ _ (by omega)).symm
    · exact (b1 ▸ at' 1 _ _ (by omega)).symm
    · exact (b2 ▸ at' 2 _ _ (by omega)).symm
    · exact (b3 ▸ at' 3 _ _ (by omega)).symm
  · simp only [Array.make, Array.from_val, List.mem_cons, List.not_mem_nil, or_false] at k
    rcases k with rfl | rfl | rfl | rfl
    exacts [b0 ▸ c _ _, b1 ▸ c _ _, b2 ▸ c _ _, b3 ▸ c _ _]
theorem pre_wipe (x : relation.Pre) : blocks.wipe x ⦃ _ => True ⦄ := by
  unfold blocks.wipe
  rw [Glaze.array_zeroize _ 0#i32 (fun _ => rfl), Glaze.array_zeroize _ 0#u8 (fun _ => rfl), Glaze.array_zeroize _ 0#u64 (fun _ => rfl),
    Glaze.array_zeroize _ 0#u64 (fun _ => rfl)]
  simp
theorem depth_spec (w64 : Words64) (n : Usize) (h : n.val ≤ 2 ^ 32) : blocks.depth n ⦃ r => r.val = Glaze.depth n.val ⦄ :=
  spec_mono (Glaze.depth_spec w64 n (by omega)) fun _ h => h.1
theorem verified_spec (place size t : Usize) (h : place.val < size.val ∧ 1 ≤ t.val ∧ t.val ≤ size.val + 1 ∧ size.val < 2 ^ 31) :
    blocks.verified place size t ⦃ r => nats r.val = verified place.val size.val t.val ⦄ := by
  have := usize_big
  unfold blocks.verified
  step as ⟨i, hi⟩
  unfold blocks.verified_loop
  refine index_loop _ (fun k v => 1 ≤ k ∧ nats v.val = verified place.val size.val k) _ _ _ _ (by simpa using h.2.1) (by simp [verified, nats]) ?_ ?_
  · intro s it it' v hs e ⟨h1, hv⟩
    have l : v.val.length = s.val - 1 := by simpa [verified] using congrArg List.length hv
    simp only [blocks.verified_loop.body, e, bind_tc_ok]
    step as ⟨a, ea⟩; step as ⟨b, eb⟩; step as ⟨c, ec⟩; step as ⟨w, ew⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [ew, nats_append, hv, verified, verified, show s.val + 1 - 1 = s.val - 1 + 1 by omega, List.range'_concat, List.map_append,
      show 1 + 1 * (s.val - 1) = s.val by omega]
    simp [nats, ec, eb, ea]
  · intro it it' v e ⟨_, hv⟩
    simp only [blocks.verified_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
theorem verified_lt {place size T l} (h : 0 < size) (m : l ∈ verified place size T) : l < size := by
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
  exact Nat.mod_lt _ h
variable (n : Usize) (hn : 1 ≤ n.val ∧ n.val ≤ 64)
include hn
theorem shorts_spec (b : Slice U8) : blocks.shorts n b ⦃ r => List.Forall₂ Padded r.val (cut n.val (b.length / n.val) (bytes b.val)) ⦄ := by
  unfold blocks.shorts
  step as ⟨m, hm⟩
  have hm : m.val = b.length / n.val := by simpa using hm
  step with alloc.vec.from_elem_spec (core.clone.CloneArray 64#usize core.clone.CloneU8) _ m (array_clone _) as ⟨v0, e0⟩
  have l0 : v0.val.length = m.val := by rw [e0, List.length_replicate]
  unfold blocks.shorts_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec Digest) => v.val.length = m.val ∧ List.Forall₂ Padded (v.val.take k) (cut n.val k (bytes b.val)) ∧
    ∀ j, k ≤ j → ∀ h : j < v.val.length, v.val[j] = Array.repeat 64#usize 0#u8) _ _ _ _ (by simp) ⟨l0, by simp [cut], fun j _ h => by simp [e0]⟩ ?_ ?_
  · intro j it it' v hj e ⟨h1, h2, h3⟩
    have hj : j.val < m.val := by simpa [l0] using hj
    have : (j.val + 1) * n.val ≤ b.val.length := (Nat.le_div_iff_mul_le (by omega)).1 (by rw [hm] at hj; exact hj)
    have p : (j.val + 1) * n.val = j.val * n.val + n.val := by ring
    have := b.property
    simp only [blocks.shorts_loop.body, e, bind_tc_ok]
    step as ⟨a, back, ha, hback⟩
    step as ⟨s, back1, s1, s2, s3⟩
    step as ⟨i1, e1⟩; step as ⟨i2, e2⟩
    have : i2.val * n.val ≤ Usize.max := by rw [e2]; omega
    step as ⟨i3, e3⟩
    rw [e2] at e3
    step as ⟨t, g1, g2⟩
    have : s.length = t.length := by rw [s2, g2]; omega
    step as ⟨u, f2⟩
    have lt : t.val.length = n.val := by have : t.val.length = i3.val - i1.val := g2; omega
    have ev : (back (back1 u)).val = v.val.set j.val (back1 u) := by rw [hback]; exact alloc.vec.Vec.set_val_eq ..
    refine ⟨_, rfl, by rw [ev]; simpa using h1, ?_, fun i hi h => ?_⟩
    · rw [ev, List.take_add_one, List.take_set_of_le le_rfl, List.getElem?_set_self (by omega), cut, List.range_succ, List.map_append]
      refine List.rel_append h2 (.cons ?_ .nil)
      have et : bytes t.val = ((bytes b.val).drop (n.val * j.val)).take n.val := by
        rw [g1, ← bytes_drop, ← bytes_take, List.slice, e1, e3, p, Nat.add_sub_cancel_left, Nat.mul_comm]
      rw [Padded, s3, f2, ha, h3 _ le_rfl, Glaze.Argument.setSlice_zero _ _ (by simp; omega), bytes_append, Glaze.Argument.zeros_drop]
      dsimp only
      rw [← et, bytes_length]; rfl
    · simp only [ev] at h ⊢
      rw [List.getElem_set_ne (by omega)]; exact h3 i (by omega) _
  · intro it it' v e ⟨h1, h2, _⟩
    simp only [blocks.shorts_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp [h1, l0]), show (alloc.vec.Vec.len v0).val = b.length / n.val by simp [l0, hm]] at h2
theorem packed_spec (w64 : Words64) (d : Slice Digest) (h : d.length < 2 ^ 32) :
    blocks.packed n d ⦃ r => text r = d.val.flatMap (used n.val) ∧ r.length = n.val * d.length ⦄ := by
  have big := w64.max
  have b (k : ℕ) (hk : k ≤ d.val.length) : n.val * k ≤ 64 * 2 ^ 32 := Nat.mul_le_mul hn.2 (by scalar_tac)
  unfold blocks.packed
  have := b d.len.val (by simp)
  step as ⟨m, hm⟩
  unfold blocks.packed_loop
  refine index_loop _ (fun k v => text v = (d.val.take k).flatMap (used n.val) ∧ v.val.length = n.val * k) _ _ _ _ (by simp) (by simp [text]) ?_ ?_
  · intro j it it' v hj e ⟨h1, h2⟩
    have hj : j.val < d.val.length := by simpa using hj
    have := b j.val hj.le
    simp only [blocks.packed_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩; step as ⟨s, s1, s2⟩; step as ⟨w, ew⟩
    refine ⟨_, rfl, ?_, by rw [ew, List.length_append, h2, Nat.mul_succ]; scalar_tac⟩
    rw [text, ew, bytes_append, ← text, h1, List.take_succ_eq_append_getElem hj, List.flatMap_append, Glaze.Argument.head_of s1, ← ha]; simp
  · intro it it' v e ⟨h1, h2⟩
    simp only [blocks.packed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h1, by simpa using h2⟩

end Refine.GlazeJoined
