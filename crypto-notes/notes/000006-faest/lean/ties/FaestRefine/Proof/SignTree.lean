import FaestRefine.Proof.SignDefs
import FaestRefine.Proof.Tree
import FaestRefine.Proof.Signature
/-! tree.rs: the signer's tree and its opening -/
namespace FaestRefine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits
variable (E : Env)

theorem tree_expand_spec (root : K) (b : Bytes 16#usize) (iv : BitVec 128) (h : Enc b.val iv) :
    tree.Tree.expand E.p root b ⦃ t => TreeOf E t iv root.val ⦄ := by
  have := Params.L_ge E.ok
  have := E.ok.tau_ge
  unfold tree.Tree.expand
  step with nodes_spec E as ⟨n, hn⟩
  step as ⟨g, hg⟩
  step as ⟨v, hv, hv'⟩
  · rfl
  have : 0 < v.val.length := by simp [hv]; omega
  step as ⟨_, back, _, hb⟩
  step as ⟨w, hw, _⟩
  have e : nodeKeys (back root) = E.C.noKeys.setIfInBounds 0 root.val := by
    rw [hb, nodeKeys_set, show nodeKeys v = E.C.noKeys by simp [nodeKeys, noKeys, hv, hg, hn]]; rfl
  refine spec_mono (complete_spec E h (by simp [hb, ← hn, hv']) (fun _ => false) w.deref
    (by simp [alloc.vec.Vec.deref, hw, tab, hn])) fun t ⟨h1, h2, h3⟩ => ?_
  rw [e] at h1 h2
  exact ⟨h2, h3, h1⟩

theorem TreeOf.coms {t iv r} (h : TreeOf E t iv r) :
    bits t.leaf_commitments.val = ((leavesOf E iv r).map (·.map (·.2))).flatMap bitsL := by
  rw [h.leaves.coms, leavesOf, leaves_eq]
  simp only [Env.flat, bitsL, List.map_flatMap, List.flatMap_assoc, List.flatMap_map, tab, List.map_map, Function.comp_def]

theorem hidden_commitments_spec {c : challenge.Chall3} {δ : E.C.Chal} (hc : ChalOf E c δ) (s : Slice U8)
    (f : Nat → Nat → E.C.Com) (hs : bits s.val = bitsL (E.flat f E.tau)) :
    c.hidden_commitments s ⦃ r => bits r.val = bitsL (tab E.tau fun i => f i (E.C.idx δ i)) ⦄ := by
  have hz := E.sizes
  have ht := E.p_tau
  obtain ⟨p, x⟩ := c
  obtain rfl : p = E.p := hc.params
  unfold challenge.Chall3.hidden_commitments
  step with leaf_commitment_bytes_spec E as ⟨wd, hwd⟩
  have : E.tau * wd.val ≤ 17 * 48 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨n, hn⟩
  step as ⟨v, hv, hv'⟩
  refine index_loop _ (fun n (r : alloc.vec.Vec U8) => bits r.val = bitsL (tab E.tau fun i => if i < n then f i (E.C.idx δ i) else 0))
    _ _ _ _ (by simp) ?_ ?_ ?_
  · refine List.ext_getElem (by simp [hv, hn, ← hwd, tab, ht, Nat.mul_left_comm]) fun i h1 h2 => ?_
    rw [(bitsL_zero _).2 (by simp [tab]) _ (List.getElem_mem h2), ← List.getD_eq_getElem _ false, getD_bits, hv]
    simp [List.getElem?_replicate]; split <;> simp [Byte.testBit]
  · intro i it it' r hi e hr
    rw [E.p_tau] at hi
    have hj : E.C.idx δ i.val < E.P.N i.val := idx_lt δ _
    have hN : E.P.N i.val ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) (E.d_le _)
    have hm := E.first_mono (show i.val + 1 ≤ E.tau by omega)
    rw [E.first_succ, E.first_tau] at hm
    simp only [challenge.Chall3.hidden_commitments_loop.body, e, bind_tc_ok]
    step with hidden_leaf_spec E hc i hi as ⟨j, hj'⟩
    step with leaf_index_spec E i j (by omega) (by omega) as ⟨q, hq⟩
    have h2 := congrArg List.length hs
    have h3 := congrArg List.length hr
    simp [E.length_flat, E.first_tau, ← hwd, Nat.mul_left_comm, tab] at h2 h3
    have : (q.val + 1) * wd.val ≤ E.P.L * wd.val := Nat.mul_le_mul_right _ (by omega)
    have : (i.val + 1) * wd.val ≤ E.tau * wd.val := Nat.mul_le_mul_right _ (by omega)
    have : E.P.L * wd.val ≤ 22528 * 48 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨a, ha⟩; step as ⟨a1, ha1⟩; step as ⟨a2, ha2⟩
    step as ⟨t, back, ht0, ht1, ht2⟩
    step as ⟨c, hc⟩; step as ⟨c1, hc1⟩; step as ⟨c2, hc2⟩
    step as ⟨u, hu, hu'⟩
    step as ⟨y, hy⟩
    · rw [ht1, hu', ha2, ha, ha1, hc2, hc, hc1, Nat.add_mul, Nat.add_mul]; omega
    have hl : q.val < (E.flat f E.tau).length := by rw [E.length_flat, E.first_tau]; omega
    refine ⟨_, rfl, ?_⟩
    rw [show (back y).val = r.val.setSlice! (i.val * wd.val) y.val by simp [ht2, ha, alloc.vec.Vec.val, alloc.vec.Vec.setSlice!],
      bits_set_entry hwd hr (by simpa [tab]) (x := f i.val (E.C.idx δ i.val)) (by
        rw [hy, hu, hc, hc2, hc1, bits_slice_entry hwd hs hl, ← List.getD_eq_getElem _ 0, hq, hj', E.getD_flat _ _ hi hj])]
    refine congrArg _ (List.ext_getElem (by simp [tab]) fun k _ _ => ?_)
    simp only [tab, List.getElem_set, List.getElem_map, List.getElem_range]
    grind
  · intro it it' r e hr
    simp only [challenge.Chall3.hidden_commitments_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hr.trans (congrArg _ (List.map_congr_left fun i hi => if_pos (ht ▸ List.mem_range.1 hi)))⟩

theorem tree_open_spec {t iv r} (h : TreeOf E t iv r) {c : challenge.Chall3} {δ : E.C.Chal} (hc : ChalOf E c δ) :
    t.open c ⦃ o => bits o.hidden_commitments.val = bitsL (tab E.tau fun i =>
        ((((leavesOf E iv r).map (·.map (·.2))).getD i []).getD (E.C.idx δ i) 0 : E.C.Com)) ∧
      o.nodes.val.map (·.val) = (E.C.revealed δ).map fun α => (E.C.fullKeys iv r).getD α 0 ⦄ := by
  unfold tree.Tree.open
  step with revealed_nodes_spec E hc as ⟨rv, hr⟩
  have : tree.Tree.open_loop ⟨0#usize, rv.len⟩ t rv (alloc.vec.Vec.with_capacity K rv.len) ⦃ x => x.1 = t ∧
      x.2.val.map (·.val) = (E.C.revealed δ).map fun α => (E.C.fullKeys iv r).getD α 0 ⦄ := by
    rw [← hr, ← h.nodes]
    refine index_loop _ (fun n (x : alloc.vec.Vec K) =>
      x.val.map (·.val) = ((rv.val.take n).map (·.val)).map fun α => (nodeKeys t.nodes).getD α 0) _ _ _ _ (by simp)
      (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
    · intro i it it' x hi e hx
      have hi' : i.val < rv.val.length := by simpa using hi
      have hl : x.val.length = i.val := by have := congrArg List.length hx; simp at this; omega
      have := ((mem_revealed δ rv.val[i.val].val).1 (hr ▸ List.mem_map_of_mem (List.getElem_mem hi'))).2.1
      have := h.size
      simp only [tree.Tree.open_loop.body, e, bind_tc_ok]
      step as ⟨q, hq⟩
      step as ⟨g, hg⟩
      step as ⟨y, hy⟩
      refine ⟨_, rfl, ?_⟩
      rw [hy, List.take_succ_eq_append_getElem hi', List.map_append, hx, List.map_append, List.map_append, ← hq, hg]
      simp only [List.map_singleton, nodeKeys_getD _ (show q.val < t.nodes.val.length by scalar_tac)]
    · intro it it' x e hx
      simpa [tree.Tree.open_loop.body, e] using hx
  step with this as ⟨t', ns, ht, hn⟩
  subst t'
  step with hidden_commitments_spec E hc t.leaf_commitments.deref (fun i j => (E.C.leafAt (uhash E iv) iv (E.C.fullKeys iv r) i j).2)
    (by rw [show t.leaf_commitments.deref.val = t.leaf_commitments.val by simp [alloc.vec.Vec.deref]]; simpa [Env.flat, List.map_flatMap, tab, Function.comp_def] using h.leaves.coms) as ⟨v, hv⟩
  refine ⟨hv.trans (congrArg _ (List.map_congr_left fun i hi => ?_)), hn⟩
  have hi := List.mem_range.1 hi
  rw [leavesOf, leaves_coms_eq, range_map_getD _ _ hi, range_map_getD _ _ (idx_lt δ i)]

end FaestRefine
