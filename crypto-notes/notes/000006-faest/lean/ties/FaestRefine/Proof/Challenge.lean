import FaestRefine.Proof.Basic
import FaestRefine.Proof.ChallengeScan
/-! challenge.rs -/
namespace FaestRefine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits
variable (E : Env)
variable {c : challenge.Chall3} {δ : E.C.Chal}

theorem chall3_from_bytes_spec (b : Bytes 16#usize) (ch3 : E.C.Key) (h : Enc b.val ch3) :
    challenge.Chall3.from_bytes E.p b ⦃ r => match r with
      | none => E.C.grindOk ch3 = false
      | some c => E.C.grindOk ch3 = true ∧ ChalOf E c (ch3.setWidth _) ⦄ := by
  have hs := E.sizes
  have hb : (core.num.U128.from_le_bytes b).bv = ch3 := by rw [u128_from_le, h, Faest.ofBits_toBits]
  simp only [challenge.Chall3.from_bytes, Std.lift, bind_tc_ok]
  step with n_delta_spec as ⟨n, hn⟩
  step as ⟨y, _, hy⟩
  have : y = 0#u128 ↔ E.C.grindOk ch3 = true := by
    rw [grindOk_iff E.ok, UScalar.eq_equiv_bv_eq, hy, hb, hn]
    refine ⟨fun h j hj => ?_, fun h => bv_ext fun j _ => by simp [h]⟩
    simpa [Nat.add_sub_cancel' hj] using congrArg (·.getLsbD (j - E.P.nD)) h
  split <;> rename_i hz <;> rw [this] at hz
  · exact (spec_ok _).2 ⟨hz, rfl, hb.trans (eq_setWidth_of_grindOk E.ok hz)⟩
  · simpa using hz

theorem chall3_to_bytes_spec (h : ChalOf E c δ) : c.to_bytes ⦃ r => Enc r.val (δ.setWidth 128) ⦄ := by
  simpa only [challenge.Chall3.to_bytes, spec_ok, core.num.U128.to_le_bytes, Array.from_val, h.bits] using to_le c.bits.bv rfl

theorem hidden_leaf_spec (h : ChalOf E c δ) (i : Usize) (hi : i.val < E.tau) :
    c.hidden_leaf i ⦃ r => r.val = E.C.idx δ i.val ⦄ := by
  have hs := E.sizes
  have hl := Params.lo_add_d_le E.ok hi
  have hd := E.P.d_le_d0 i.val
  have hN := E.P.N_pos i.val
  simp only [challenge.Chall3.hidden_leaf, h.params, Std.lift, bind_tc_ok]
  step with columns_spec as ⟨r, hr, _⟩
  step as ⟨y, hy, _⟩
  step with vector_leaves_spec as ⟨n, hn⟩
  step as ⟨z, hz⟩
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [hz, hn, testBit_idx, UScalar.cast_val_eq, hy, hr, Params.N, Nat.testBit_mod_two_pow,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show c.bits.val.testBit _ = c.bits.bv.getLsbD _ from rfl, h.bits]
  have := System.Platform.numBits_eq
  by_cases hj : j < E.P.d i.val <;> simp [hj]; grind

theorem hidden_path_spec (v : alloc.vec.Vec Bool) (a : Usize) (h : a.val < v.val.length) :
    challenge.Chall3.hidden_nodes_loop0_loop0 v a ⦃ r => r.val.length = v.val.length ∧
      ∀ x, r.val[x]! = true ↔ v.val[x]! = true ∨ x ≠ 0 ∧ isAnc x a.val = true ⦄ := by
  refine loop.spec_decr_nat (·.2.val) (fun s => s.1.val.length = v.val.length ∧ s.2.val < v.val.length ∧
    ∀ x, s.1.val[x]! = true ∨ x ≠ 0 ∧ isAnc x s.2.val = true ↔ v.val[x]! = true ∨ x ≠ 0 ∧ isAnc x a.val = true) _ _ _ ?_ ⟨rfl, h, by simp⟩
  rintro ⟨w, n⟩ ⟨h1, h2, h3⟩
  simp only [challenge.Chall3.hidden_nodes_loop0_loop0.body] at *
  step*
  · refine ⟨by simp [*], by omega, fun x => ?_, by scalar_tac⟩
    rw [← h3, isAnc_iff x n.val, index_mut_back_post, node1_post, i_post]
    by_cases hx : x = n.val
    · simp [hx, h1, h2]; scalar_tac
    · have := @isAnc_le x ((n.val - 1) / 2)
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hx), Ne.symm hx]; grind
  · refine ⟨h1, fun x => ?_⟩
    have := @isAnc_le x n.val
    have : n.val = 0 := by scalar_tac
    rw [← h3]; grind

/-- The node of the hidden leaf of vector `i`, and what follows it. -/
theorem hidden_node_spec (h : ChalOf E c δ) (i : Usize) (hi : i.val < E.tau) {α : Type} (k : Usize → Result α) (post : α → Prop)
    (hk : ∀ a : Usize, a.val = E.P.pos i.val (E.C.idx δ i.val) → a.val < 2 * E.P.L - 1 → k a ⦃ post ⦄) :
    (do let j ← c.hidden_leaf i; let a ← c.params.leaf_node i j; k a) ⦃ post ⦄ := by
  have := idx_lt δ i.val
  step with hidden_leaf_spec as ⟨j, hj⟩
  rw [h.params]
  step with leaf_node_spec as ⟨a, ha⟩
  exact hk a (hj ▸ ha) (ha ▸ Params.pos_lt E.ok hi (hj ▸ this))

theorem hidden_nodes_spec (h : ChalOf E c δ) : c.hidden_nodes ⦃ r => r.val = tab (2 * E.P.L - 1) (E.C.hidden δ) ⦄ := by
  have hL := Params.L_ge E.ok
  have ht := Params.tau_pos E.ok
  have hp : c.params.tau.val = E.tau := h.params ▸ E.p_tau
  simp only [challenge.Chall3.hidden_nodes, challenge.Chall3.hidden_nodes_loop0]
  have := h.params ▸ nodes_spec E
  step with this as ⟨n, hn⟩
  step as ⟨v, hv⟩
  step as ⟨_, back, _, hb⟩
  · simp [hv]; omega
  refine index_loop _ (fun k (w : alloc.vec.Vec Bool) => w.val.length = n.val ∧
    ∀ x, w.val[x]! = true ↔ x = 0 ∨ ∃ i < k, isAnc x (E.P.pos i (E.C.idx δ i)) = true) _ _ _ _ (by simp) ⟨by simp [hb, hv], fun x => ?_⟩ ?_ ?_
  · obtain ⟨m, hm⟩ : ∃ m, n.val = m + 1 := ⟨n.val - 1, by omega⟩
    cases x <;> simp [hb, hv, hm, List.replicate_succ, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  · intro i it it' w hi e ⟨h1, h2⟩
    simp only [challenge.Chall3.hidden_nodes_loop0.body, e, bind_tc_ok]
    refine hidden_node_spec E h i (by omega) _ _ fun a ha hl => ?_
    step with hidden_path_spec as ⟨w', h3, h4⟩
    refine ⟨w', rfl, by omega, fun x => ?_⟩
    rw [h4, h2, Nat.exists_lt_succ_right, ha]
    by_cases hx : x = 0 <;> simp [hx]
  · intro it it' w e ⟨h1, h2⟩
    simp only [challenge.Chall3.hidden_nodes_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨w, rfl, List.ext_getElem (by simp [tab, h1, hn]) fun x hx _ => Bool.eq_iff_iff.2 ?_⟩
    rw [← getElem!_pos, h2, hp]
    simpa [tab, hidden_iff] using fun h => ⟨0, ht, h ▸ isAnc_zero _⟩

theorem insert_spec (v : alloc.vec.Vec Usize) (a n : Usize) (hn : n.val = v.val.length)
    (h : (v.val.map (·.val)).Pairwise (· > ·)) (ha : a.val ∉ v.val.map (·.val)) :
    challenge.Chall3.revealed_nodes_loop0_loop0 ⟨0#usize, n⟩ v a ⦃ (w : alloc.vec.Vec Usize) (b : Usize) =>
      ((w.val ++ [b]).map (·.val)).Pairwise (· > ·) ∧ (w.val ++ [b]).Perm (a :: v.val) ⦄ := by
  refine index_loop _ (fun k (s : alloc.vec.Vec Usize × Usize) => ∃ l r, s.1.val = l ++ r ∧ l.length = k ∧
    (l.map (·.val) ++ r.map (·.val)).Pairwise (· > ·) ∧ (∀ z ∈ l.map (·.val), s.2.val < z) ∧ s.2.val ∉ r.map (·.val) ∧
    (s.2 :: s.1.val).Perm (a :: v.val)) _ _ _ _ (by simp) ⟨[], v.val, rfl, rfl, h, by simp, ha, .rfl⟩ ?_ ?_
  · rintro i it it' ⟨w, b⟩ hi e ⟨l, r, h1, h2, h3, h4, h5, h6⟩
    have hl : w.val.length = v.val.length := by simpa using h6.length_eq
    obtain _ | ⟨y, r⟩ := r
    · simp at h1; grind
    have := insert_step h3 h4 h5
    dsimp only at h1 h6 this
    have hy : w.val[i.val]'(by omega) = y := by simp [← h2, show w.val = _ from h1]
    simp only [challenge.Chall3.revealed_nodes_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    obtain rfl := hx.trans hy
    split <;> rename_i hc
    · step as ⟨z, back, hz, hb⟩
      subst hz hb
      rw [if_pos (by scalar_tac)] at this
      have hw : (w.set i b).val = l ++ [b] ++ r := by simp [h1, ← h2]
      refine ⟨_, rfl, l ++ [b], r, hw, by simp [h2], by simpa using this.1, by simpa [hy] using this.2.1, hy ▸ this.2.2, .trans ?_ h6⟩
      rw [hw, hy, h1, List.append_assoc]
      exact (List.perm_middle.cons _).trans ((List.Perm.swap ..).trans (List.perm_middle.symm.cons _))
    · rw [if_neg (by scalar_tac)] at this
      exact (spec_ok _).2 ⟨_, rfl, l ++ [x], r, by simp [h1], by simp [h2], by simpa using h3, by simpa using this.1, this.2, h6⟩
  · rintro it it' ⟨w, b⟩ e ⟨l, r, h1, h2, h3, h4, h5, h6⟩
    have hl : w.val.length = v.val.length := by simpa using h6.length_eq
    obtain rfl : r = [] := by simp [show w.val = _ from h1] at hl; exact List.eq_nil_of_length_eq_zero (by omega)
    simp only [challenge.Chall3.revealed_nodes_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, (List.perm_append_singleton ..).trans h6⟩
    simp_all [List.pairwise_append]

theorem Scan.front {C : Ctx} {δ : C.Chal} {u : List Usize} {g p rev} (h : Scan δ p ((u.drop g).map (·.val)) rev)
    (hp : C.hidden δ p = true) : g < u.length ∧ u[g]!.val ≤ 2 * p := by
  have hg : g < u.length := by simpa using List.length_pos_of_mem ((h.q_mem p).2 ⟨hp, le_rfl, by omega⟩)
  rw [List.drop_eq_getElem_cons hg] at h
  exact ⟨hg, getElem!_pos u g hg ▸ ((h.q_mem _).1 List.mem_cons_self).2.2⟩

theorem scan_spec (v : alloc.vec.Vec Usize) (hv : 0 < v.val.length) (hb : v.val.length + v.val[0]!.val ≤ 2 ^ 20)
    (h : Scan δ (E.P.L - 1) (v.val.map (·.val)) []) (n : Usize) :
    challenge.Chall3.revealed_nodes_loop1 v (.with_capacity Usize n) 0#usize ⦃ r => r.val.map (·.val) = E.C.revealed δ ⦄ := by
  refine loop.spec_decr_nat (fun s => s.1.val[s.2.2.val]!.val) (fun s => s.2.2.val < s.1.val.length ∧
    s.2.1.val.length ≤ s.1.val.length ∧ s.1.val.length + s.1.val[s.2.2.val]!.val ≤ 2 ^ 20 ∧
    ∃ t, Scan δ t ((s.1.val.drop s.2.2.val).map (·.val)) (s.2.1.val.map (·.val))) _ _ _ ?_
    ⟨hv, by simp [alloc.vec.Vec.with_capacity], hb, _, h⟩
  rintro ⟨q, rev, f⟩ ⟨h1, h2, h3, t, h4⟩
  simp only [challenge.Chall3.revealed_nodes_loop1.body, Std.lift, bind_tc_ok] at *
  rw [getElem!_pos q.val f.val h1] at *
  rw [List.drop_eq_getElem_cons h1, List.map_cons] at h4
  step as ⟨a, ha⟩
  rw [← ha] at h3 h4 ⊢
  split
  · step as ⟨b, hb⟩
    have hx : (b ^^^ 1#usize).val = if a.val % 2 = 0 then a.val else a.val + 2 := by
      rw [UScalar.val_xor, hb]; split
      · exact (Nat.xor_one_of_odd ⟨a.val / 2, by omega⟩).trans (by omega)
      · exact (Nat.xor_one_of_even ⟨(a.val + 1) / 2, by omega⟩).trans (by omega)
    have h0 : a.val ≠ 0 := by scalar_tac
    step as ⟨s, hs⟩
    · rw [hx]; split <;> scalar_tac
    step; step as ⟨p, hp⟩; step as ⟨u, hu⟩; step as ⟨g, hg⟩; step as ⟨y, hy⟩
    have hl : u.val.length = q.val.length + 1 := by simp [hu]
    have hd := List.drop_eq_getElem_cons (l := u.val) (i := g.val) (by omega)
    have hs' : a.val = 2 * p.val + 1 ∧ s.val = 2 * p.val + 2 ∨ a.val = 2 * p.val + 2 ∧ s.val = 2 * p.val + 1 := by
      rw [hs, hx]; split <;> omega
    obtain ⟨h5, h6⟩ := h4.step (y := y.val) (r := (u.val.drop (g.val + 1)).map (·.val)) hs'
      (by rw [← List.map_cons, hy, ← hd, hu, hg, List.drop_append_of_le_length h1]; simp)
    split <;> rename_i hc
    · rw [if_pos (by rw [hc])] at h6
      step as ⟨k, hk⟩
      rw [show g.val + 1 = k.val by omega] at h6
      have := h6.front h5
      exact ⟨by omega, by omega, by omega, ⟨_, h6⟩, by omega⟩
    · rw [if_neg (by scalar_tac), ← List.map_cons, hy, ← hd] at h6
      step as ⟨k, hk⟩
      have := h6.front h5
      exact ⟨by omega, by simp [hk]; omega, by omega, ⟨_, by simpa [hk] using h6⟩, by omega⟩
  · simpa using Scan.stop ((by scalar_tac : a.val = 0) ▸ h4)

theorem revealed_nodes_spec (h : ChalOf E c δ) : c.revealed_nodes ⦃ r => r.val.map (·.val) = E.C.revealed δ ⦄ := by
  have hs := E.sizes
  have ht : 0 < E.tau := Params.tau_pos E.ok
  have hp : c.params.tau.val = E.tau := h.params ▸ E.p_tau
  have hn := h.params ▸ n_delta_spec E
  simp only [challenge.Chall3.revealed_nodes]
  step with hn
  step
  step as ⟨n, _⟩
  have : challenge.Chall3.revealed_nodes_loop0 ⟨0#usize, c.params.tau⟩ c.params.id c.params.even_mansour c.params.ell c.params.tau
      c.params.w_grind c.params.t_open c.bits (.with_capacity Usize n) ⦃ r => r.val.length = E.tau ∧ (r.val.map (·.val)).Pairwise (· > ·) ∧
      ∀ x, x ∈ r.val.map (·.val) ↔ ∃ i < E.tau, x = E.P.pos i (E.C.idx δ i) ⦄ := by
    refine index_loop _ (fun k (r : alloc.vec.Vec Usize) => r.val.length = k ∧ (r.val.map (·.val)).Pairwise (· > ·) ∧
      ∀ x, x ∈ r.val.map (·.val) ↔ ∃ i < k, x = E.P.pos i (E.C.idx δ i)) _ _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
    · intro i it it' w hi e ⟨h1, h2, h3⟩
      simp only [challenge.Chall3.revealed_nodes_loop0.body, e, bind_tc_ok]
      refine hidden_node_spec E h i (by omega) _ _ fun a ha hl => ?_
      have hm : a.val ∉ w.val.map (·.val) := fun hm => by
        obtain ⟨j, hj, e⟩ := (h3 _).1 hm
        have := (Params.pos_inj E.ok (hp ▸ hi :) (idx_lt δ _) (hp ▸ hj.trans hi :) (idx_lt δ _) (ha ▸ e)).1
        omega
      step with insert_spec as ⟨w', b, h4, h5⟩
      have hl : w'.val.length = i.val := by simpa [h1] using h5.length_eq
      step as ⟨u, hu⟩
      refine ⟨u, rfl, by simp [hu, hl], hu ▸ h4, fun x => ?_⟩
      rw [hu, (h5.map _).mem_iff, List.map_cons, List.mem_cons, h3, Nat.exists_lt_succ_right, ha, or_comm]
    · intro it it' w e hw
      simpa [challenge.Chall3.revealed_nodes_loop0.body, e, hp] using hw
  step with this as ⟨v, h1, h2, h3⟩
  step with hn
  have hv := Scan.start (C := E.C) E.ok h2 h3
  refine scan_spec E v (by omega) ?_ hv _
  have := (hv.q_mem v.val[0]!.val).1 (List.mem_map_of_mem (by rw [getElem!_pos v.val 0 (by omega)]; simp))
  have : E.C.P.L = E.P.L := rfl
  omega

end FaestRefine
