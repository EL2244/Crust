import FaestRefine.Proof.LiftGates
import FaestRefine.Proof.LiftMasks
/-! vole.rs: the lift to the field -/
namespace FaestRefine.Lift
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits
variable (E : Env)
variable {M : BitMatrix} {Y : E.C.Cols}

theorem masks_from_lanes_spec {f : Nat → Nat → Bool} (h : Is M 128 10 f) :
    vole.masks_from_lanes M ⦃ r => r.val = tab 10 fun m => ⟨bvOfFn 128 fun l => f l m⟩ ⦄ := by
  unfold vole.masks_from_lanes
  step*
  step with transpose_spec h as ⟨N, hN⟩
  step with to_elements_spec hN as ⟨v, hv⟩
  step as ⟨t, ht⟩
  · simp [*, deref_val, tab]
  simp [*, deref_val, tab]

/-- Mixing rows with a matrix given by its columns multiplies each lane by it. -/
theorem mix_lanes_spec {n b : Nat} {W : BitMatrix} {cols : Vector (BitVec 128) n} (hW : Lanes W cols) (z : Nat → BitVec n)
    (h : Is M n b fun j l => (z l).getLsbD j) : M.mix_rows W ⦃ r => Is r 128 b fun j l => (matVec cols (z l)).getLsbD j ⦄ :=
  spec_mono (mix_rows_spec h hW) fun _ hr => hr.congr fun j _ l _ => by
    rw [getLsbD_matVec]; exact parity_congr fun _ _ => Bool.and_comm ..

theorem _root_.FaestRefine.lift_spec (h : ColsOf E M Y) {N : BitMatrix} (g : Nat → BitVec 312) (hN : Is N 312 10 fun e m => (g m).getLsbD e) :
    vole.lift_to_field E.p M N ⦃ (q : alloc.vec.Vec K) (qbar : Std.Array K 10#usize) =>
      q.val = (E.C.liftRows Y).toList ∧ qbar.val = (E.C.maskShares Y g).toList ⦄ := by
  have := E.sizes
  have hl : E.P.lhat = E.ell + 10 * E.P.d 0 := rfl
  have hrow : ∀ j < E.P.nD, ∀ l, (Y.getD j 0).getLsbD l = (E.C.row Y l).getLsbD j := fun j hj l => by
    rw [row, getLsbD_bvOfFn, decide_eq_true hj, Bool.true_and]
  have he := E.p_ell
  unfold vole.lift_to_field
  step with tables_spec as ⟨t, ht⟩
  step with slice_cols_spec E h as ⟨A, hA⟩
  step with mix_lanes_spec (ht ▸ E.w_crt) (E.C.row Y) (hA.congr fun j hj l _ => by simpa using hrow j hj l) as ⟨B, hB⟩
  step with transpose_spec hB as ⟨B', hB'⟩
  step with to_elements_spec hB' as ⟨q, hq⟩
  step with stream_bits_spec as ⟨n, hn⟩
  step with slice_cols_spec E h as ⟨R, hR⟩
  step with transpose_spec hR as ⟨R', hR'⟩
  rw [show n.val - E.p.ell.val = 10 * E.P.d 0 by omega, he] at hR'
  replace hR' := hR'.congr fun l _ j hj => hrow j hj _
  step as ⟨z, hz⟩
  step as ⟨k, hk⟩
  have : vole.lift_to_field_loop ⟨0#usize, k⟩ E.p.id E.p.even_mansour E.p.ell E.p.tau E.p.w_grind E.p.t_open R' (Array.repeat 10#usize z)
      ⦃ r => ∀ m < 10, ∀ j < E.P.nD, r.val[m]!.val.getLsbD j = (E.C.treeShare Y m).getLsbD j ⦄ := by
    refine spec_mono (fill_loop _ (fun m (v : K) => ∀ j < E.P.nD, v.val.getLsbD j = (E.C.treeShare Y m).getLsbD j) _ _ _ (by simp)
      (by scalar_tac) ?_ ?_) fun r hr m hm => hr.1 m (by simp) (hk ▸ hm)
    · intro m it it' x _ hm e _ _
      simp only [vole.lift_to_field_loop.body, e, bind_tc_ok]
      step with mask_residues_spec E hR' as ⟨v, hv⟩
      step as ⟨y, hy⟩
      exact ⟨v, hv, by rw [hy]⟩
    · intro it it' x e
      simp [vole.lift_to_field_loop.body, e]
  step with this as ⟨res, hres⟩
  step as ⟨s, hs⟩
  step with from_elements_spec as ⟨S, hS⟩
  step with n_delta_spec as ⟨d, hd⟩
  step with slice_lanes_spec hS as ⟨S', hS'⟩
  step with transpose_spec hS' as ⟨U, hU⟩
  replace hU : Is U E.P.nD 10 fun j m => (E.C.treeShare Y m).getLsbD j := by
    rw [hd, hs, Array.length_to_slice] at hU
    exact hU.congr fun j hj m (hm : m < 10) => by simpa [hm] using hres m hm j hj
  step with mix_lanes_spec (ht ▸ E.w_tree) _ hU as ⟨V, hV⟩
  step with mix_lanes_spec (ht ▸ E.w_gate) _ hN as ⟨W, hW⟩
  step with matrix_xor_spec hV hW as ⟨X, hX⟩
  step with masks_from_lanes_spec hX as ⟨a, ha⟩
  refine ⟨list_ext (by simp [hq, tab, he]) fun j hj => ?_, list_ext (by simp) fun j hj => ?_⟩
  · rw [hq, tab_bang _ (by simpa [he]), liftRows, Vector.getElem_ofFn]
    exact congrArg GF.mk (eq_bvOfFn fun _ _ => rfl).symm
  · rw [ha, tab_bang _ hj, maskShares, Vector.getElem_ofFn]
    exact congrArg GF.mk (eq_bvOfFn fun _ _ => BitVec.getLsbD_xor).symm

end FaestRefine.Lift
