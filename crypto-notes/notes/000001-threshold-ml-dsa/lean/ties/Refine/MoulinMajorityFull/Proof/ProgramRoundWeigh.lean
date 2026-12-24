import Refine.MoulinMajorityFull.Proof.PortZero
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighFacts
import Refine.MoulinMajorityFull.Proof.ProgramVecCalls
open moulin_majority_full.field moulin_majority_full.program
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open moulin_majority_full.program (Program Wire)
variable {c : program.Program} {m : Prog}

theorem sum_flatMap' {α : Type} (f : α → ℕ) (g : α → List ℕ) (hfg : ∀ a, f a = (g a).sum) :
    ∀ l : List α, (l.map f).sum = (l.flatMap g).sum
  | [] => rfl
  | a :: l => by rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.sum_append, hfg, sum_flatMap' f g hfg l]
theorem prods_eq {c : program.Program} {m : Prog} (h : Is c m) : prods c.claims.val = m.products := by
  have e : m.claims.map (·.pairs.length) = (c.claims.val.flatMap (cw m.lists)).map (·.1.length) := by
    rw [h.claims, List.map_map]; rfl
  unfold Prog.products prods
  rw [e, List.map_flatMap]
  exact sum_flatMap' _ _ (fun r => by
    simp only [cw, List.map_map, Function.comp_def, List.length_map, List.length_range, List.map_const', List.sum_replicate,
      smul_eq_mul]; exact Nat.mul_comm _ _) _
theorem getElem_map_app {α β : Type} [Zero β] (L : List α) (φ ψ : α → β) (N : ℕ) (hφ : ∀ z ∈ L, φ z = ψ z) (n : ℕ)
    (hn : n < (L.map φ ++ List.replicate N 0).length) : (L.map φ ++ List.replicate N 0)[n] = L[n]?.elim 0 ψ := by
  by_cases h1 : n < L.length
  · rw [List.getElem_append_left (by simpa using h1), List.getElem_map, hφ _ (List.getElem_mem _),
      List.getElem?_eq_getElem h1]
    rfl
  · rw [List.getElem_append_right (by simpa using h1), List.getElem_replicate, List.getElem?_eq_none (by omega)]
    rfl
theorem empty_slice_val : (Std.Array.to_slice (Std.Array.empty U64)).val = [] := by
  rfl
theorem fp_zero : FpOk field.Fp.ZERO ∧ fpOf field.Fp.ZERO = 0 := by
  unfold FpOk fpOf field.Fp.ZERO; simp

theorem weigh_spec (h : Is c m) (hd : m.follows = false) (e : m.Closed) (r : Kp) (hr : KpOk r) (length : Usize)
    (hl : m.products ≤ length.val) :
    c.weigh r length ⦃ z => ∀ v, let w := m.weigh (m.path v) (kpOf r)
      (z.1 : alloc.vec.Vec Kp).val.length = length.val ∧ (z.2.1 : alloc.vec.Vec field.Fp).val.length = length.val ∧
      (z.2.2 : alloc.vec.Vec Kp).val.length = 1 ∧
      (∀ n < length.val, ∃ a b, (z.1 : alloc.vec.Vec Kp).val[n]? = some a ∧ KpOk a ∧ kpOf a = w.1 n ∧
        (z.2.1 : alloc.vec.Vec field.Fp).val[n]? = some b ∧ FpOk b ∧ fpOf b = w.2.1 n) ∧
      ∃ a, (z.2.2 : alloc.vec.Vec Kp).val[0]? = some a ∧ KpOk a ∧ kpOf a = w.2.2 ⦄ := by
  have hp := pts_ok h hd
  have hrec : ∀ r ∈ c.claims.val, RecOk (pts c) (c.lists.val.map (·.val)) r := fun r hr => recOk_of h hd hr
  have hv := h.values
  have hvl : c.values.val.length = m.count := by rw [← e.1, ← hv.1, List.length_map]
  have hls := lens_sum h
  unfold program.Program.weigh
  step with Prog.Vec.closed_spec h e as ⟨i, hi⟩
  have hge : length ≥ i := by
    show i.val ≤ length.val
    rw [hi]; exact hl
  simp only [massert, hge, if_true, bind_tc_ok, core.mem.take]
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, secret_new_eq]
  let c' : program.Program := { c with kept := alloc.vec.Vec.new field.Fp, values := alloc.vec.Vec.new field.Fp }
  have hp' : ∀ z ∈ pts c', FpOk z := hp
  have hrec' : ∀ r ∈ c'.claims.val, RecOk (pts c') (c'.lists.val.map (·.val)) r := hrec
  have hL0 : LeftAt m.values (fun g => (addsOf (pts c') (c'.lists.val.map (·.val)) c'.claims.val).getD g 0) 0
      (c.values : alloc.vec.Vec field.Fp).val := by
    refine ⟨by rw [← hv.1, List.length_map], hv.2, fun n hn => ?_⟩
    simp only [Nat.not_lt_zero, if_false]
    rw [← hv.1, List.getD_eq_getElem _ _ (by simpa using hn), List.getElem_map]
  have hl0 : (c.values : alloc.vec.Vec field.Fp).val.length = (c'.claims.val.map (·.len.val)).sum := by
    rw [hvl, ← hls]
  step with left_outer_spec c' hrec' hp' m.values c.values hL0 hl0 as ⟨left1, hL1⟩
  have hL2 : LeftAt m.values (fun g => (addsOf (pts c) (c.lists.val.map (·.val)) c.claims.val).getD g 0) m.count
      (left1 : alloc.vec.Vec field.Fp).val := by
    rw [← hls]; exact hL1
  clear hL1
  have hdv : (alloc.vec.Vec.deref (left1 : alloc.vec.Vec field.Fp)).val = (left1 : alloc.vec.Vec field.Fp).val := by
    simp [alloc.vec.Vec.deref]
  simp only [deref_eq, bind_tc_ok, Std.lift]
  step with field_weigh_spec r _ _ hr (by rw [hdv]; exact hL2.2.1)
    (by rw [empty_slice_val]; simp) as ⟨f, hf1, hf2⟩
  simp only [core.mem.drop, zero_eq, bind_tc_ok]
  step with alloc.vec.from_elem_spec _ zF length clone_zF
    as ⟨v3, hv3, hv3l⟩
  step with alloc.vec.from_elem_spec field.Fp.Insts.CoreCloneClone field.Fp.ZERO length (by rfl)
    as ⟨v4, hv4, hv4l⟩
  step with kp_matrix_spec r hr as ⟨mx, hmx⟩
  have hx0 : (v3 : alloc.vec.Vec Kp).val.map kpOf = List.replicate length.val 0 := by
    rw [hv3, List.map_replicate, zF_is.2]
  have hy0 : (v4 : alloc.vec.Vec field.Fp).val.map fpOf = List.replicate length.val 0 := by
    rw [hv4, List.map_replicate, fp_zero.2]
  have hxo : ∀ z ∈ (v3 : alloc.vec.Vec Kp).val, KpOk z := by
    intro z hz; rw [hv3, List.mem_replicate] at hz; rw [hz.2]; exact zF_is.1
  have hyo : ∀ z ∈ (v4 : alloc.vec.Vec field.Fp).val, FpOk z := by
    intro z hz; rw [hv4, List.mem_replicate] at hz; rw [hz.2]; exact fp_zero.1
  step with xy_outer_spec c hrec hp mx r hr hmx v3 v4 length.val hx0 hy0 hxo hyo (by rw [prods_eq h]; exact hl)
    as ⟨x1, y2, k1, k2, k3, k4⟩
  intro v
  have hpr : prods c.claims.val ≤ length.val := by rw [prods_eq h]; exact hl
  have hlists : c.lists.val.map (·.val) = m.lists := h.lists
  rw [hlists, xsOf_eq] at k3
  rw [hlists, ysOf_eq _ _ 0] at k4
  have hpl : (pOf m.lists 0 c.claims.val).length = prods c.claims.val := by
    rw [← xsOf_len (pts c) m.lists (kpOf r) 0, xsOf_eq, List.length_map]
  have hxl : (x1 : alloc.vec.Vec Kp).val.length = length.val := by
    have := congrArg List.length k3; simp only [List.length_map, List.length_append, List.length_replicate, hpl] at this; omega
  have hyl : (y2 : alloc.vec.Vec field.Fp).val.length = length.val := by
    have := congrArg List.length k4; simp only [List.length_map, List.length_append, List.length_replicate, hpl] at this; omega
  have hpv := pOf_vals h hd v
  have hw : m.weigh (m.path v) (kpOf r) = ((fun n => (pOf m.lists 0 c.claims.val)[n]?.elim 0 fun z =>
      m.val (m.path v) z.2.1 • kpOf r ^ (z.1 + 1)), (fun n => (pOf m.lists 0 c.claims.val)[n]?.elim 0 fun z =>
      m.val (m.path v) z.2.2), ((m.seen (m.path v)).zipIdx.map fun z => (z.1.2 - z.1.1.2) • kpOf r ^ (z.2 + 1)).sum) := by
    unfold Prog.weigh; rw [pOf_eq h]
  rw [hw]
  have hz1 : (alloc.slice.Slice.into_vec (Array.make 1#usize [f] (by simp)).to_slice).val = [f] := by
    simp [alloc.slice.Slice.into_vec, Array.to_slice, Array.make, alloc.vec.Vec.val]
  refine ⟨hxl, hyl, by rw [hz1]; rfl, fun n hn => ?_, ?_⟩
  · have hnx : n < (x1 : alloc.vec.Vec Kp).val.length := by omega
    have hny : n < (y2 : alloc.vec.Vec field.Fp).val.length := by omega
    refine ⟨_, _, List.getElem?_eq_getElem hnx, k1 _ (List.getElem_mem _), ?_, List.getElem?_eq_getElem hny,
      k2 _ (List.getElem_mem _), ?_⟩
    · have e1 : kpOf (x1 : alloc.vec.Vec Kp).val[n] = ((x1 : alloc.vec.Vec Kp).val.map kpOf)[n]'(by simpa using hnx) := by
        rw [List.getElem_map]
      rw [e1]; simp only [k3]
      exact getElem_map_app _ _ _ _ (fun z hz => by rw [(hpv z hz).1]) n _
    · have e1 : fpOf (y2 : alloc.vec.Vec field.Fp).val[n] = ((y2 : alloc.vec.Vec field.Fp).val.map fpOf)[n]'(by simpa using hny) := by
        rw [List.getElem_map]
      rw [e1]; simp only [k4]
      exact getElem_map_app _ _ _ _ (fun z hz => (hpv z hz).2) n _
  · refine ⟨f, by rw [hz1]; rfl, hf1, ?_⟩
    show kpOf f = ((m.seen (m.path v)).zipIdx.map fun z => (z.1.2 - z.1.1.2) • kpOf r ^ (z.2 + 1)).sum
    have e0 := empty_slice_val
    have hcl : m.claims.length = m.count := rfl
    have hsl : (m.seen (m.path v)).length = m.count := by
      simp only [Prog.seen, List.length_map, List.length_zip, e.1, hcl, min_self]
    have hL : (left1 : alloc.vec.Vec field.Fp).val.map fpOf = (m.seen (m.path v)).map fun z => z.2 - z.1.2 := by
      apply List.ext_getElem (by rw [List.length_map, List.length_map, hL2.1, hsl, e.1])
      intro n h1 h2
      have hn : n < m.count := by rw [List.length_map, hsl] at h2; exact h2
      rw [List.getElem_map, hL2.2.2 n (by simpa using h1), if_pos hn, adds_eq h hd v]
      dsimp only
      rw [List.getD_eq_getElem _ _ (by rw [e.1]; exact hn), List.getD_eq_getElem _ _ (by simp; exact hn), List.getElem_map]
      simp only [Prog.seen, List.getElem_map, List.getElem_zip]
    rw [hf2, hdv, e0, List.append_nil, hL, weighed_eq, List.zipIdx_map, List.map_map]
    rfl
end Refine.MoulinMajorityFull.Prog.Round
