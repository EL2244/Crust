import FaestRefine.Proof.SignTree
import FaestRefine.Proof.Vole
import Faest.Proof.VoleTables
/-! vole.rs: VOLECommit -/
namespace FaestRefine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits Lift
variable (E : Env)

theorem derive_u_hi_spec (root : K) (b : Bytes 16#usize) (iv : BitVec 128) (h : Enc b.val iv) :
    vole.derive_u_hi E.p root b ⦃ M => Is M 10 E.w fun m l => (E.C.prg root.val iv (2 ^ 31 - 1) (10 * E.w)).getLsbD (m * E.w + l) ⦄ := by
  have hw : 7 ≤ E.w ∧ E.w ≤ 8 := by have := E.speed; omega
  have hp := E.p_w
  have ht : tree.U_HI_TWEAK ⦃ t => t.val = 2 ^ 31 - 1 ⦄ := by unfold tree.U_HI_TWEAK; step*
  unfold vole.derive_u_hi
  step with ht as ⟨t, ht⟩
  step with prg_spec 1#usize (by simp) root b iv h as ⟨a, ha⟩
  step as ⟨g, hg⟩
  step as ⟨x, hx⟩
  step as ⟨n, hn⟩
  have : vole.derive_u_hi_loop ⟨0#usize, n⟩ E.p x (Array.repeat 10#usize 0#u8) ⦃ r => r.1 = E.p ∧
      ∀ m < 10, r.2.val[m]!.val = x.val >>> (m * E.w) % 2 ^ 8 ⦄ := by
    refine index_loop _ (fun k (r : Bytes 10#usize) => ∀ m < k, r.val[m]!.val = x.val >>> (m * E.w) % 2 ^ 8) _ _ _ _ (by simp)
      (by simp) ?_ ?_
    · intro i it it' r hi e hr
      have : i.val * E.w ≤ 9 * 8 := Nat.mul_le_mul (by omega) (by omega)
      simp only [vole.derive_u_hi_loop.body, e, bind_tc_ok, Std.lift]
      step as ⟨s, hs⟩
      step as ⟨y, hy, _⟩
      step as ⟨z, hz⟩
      refine ⟨_, rfl, fun m hm => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with c | rfl
      · rw [← hr m c, hz]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Nat.ne_of_gt c)]
      · rw [hz]; simp [show i.val < 10 by omega, hy, hs, hp]
    · intro it it' r e hr
      simpa [vole.derive_u_hi_loop.body, e, hn] using hr
  step with this as ⟨p, rows, hp', hr⟩
  subst p
  step as ⟨s, hs⟩
  refine spec_mono (matrix_from_bytes_spec _ _ _ (by simp [hs, hn]; omega)) fun M hM => ?_
  rw [hn, hp, show (E.w + 7) / 8 = 1 by omega] at hM
  refine hM.congr fun m hm l hl => ?_
  have : m * E.w ≤ 9 * 8 := Nat.mul_le_mul (by omega) (by omega)
  have : (m + 1) * E.w ≤ 10 * E.w := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul] at this
  have e := congrArg (·.testBit l) (hr m hm)
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show l < 8 by omega, decide_true, Bool.true_and] at e
  rw [getD_bits, getLsbD_prg, show (8 * 1 * m + l) / 8 = m by omega, show (8 * 1 * m + l) % 8 = l by omega,
    show (m * E.w + l) / 128 = 0 by omega, Nat.mod_eq_of_lt (by omega), decide_eq_true (by omega), Bool.true_and, ← ht]
  simp only [ha, getElem_tab] at hg
  subst hg
  rw [← show x.bv = Faest.aes 128 root.val (ivAdd iv t.val 0) from hx, hs, Array.val_to_slice]
  simpa [Byte.testBit, hm, List.getElem!_eq_getElem?_getD, BitVec.getLsbD, -BitVec.getLsbD_eq_getElem] using e

theorem mask_bits_spec (rows : Slice K) (hl : rows.length = E.tau) (high : U8) (m : Usize) (hm : m.val < 10) :
    vole.mask_bits E.p rows high m ⦃ r => ∀ j < 128, r.val.getLsbD j = if j < E.P.nD then
      (rows.val.getD (E.P.blk j) 0).val.getLsbD (m.val * E.P.d 0 + (j - E.P.lo (E.P.blk j))) else high.val.testBit (j - E.P.nD) ⦄ := by
  have hP := E.ok
  have hz := E.sizes
  have size : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
  unfold vole.mask_bits
  simp only [Std.lift, bind_tc_ok]
  step with n_delta_spec E as ⟨n, hn⟩
  step as ⟨x, hx, _⟩
  let f (j : Nat) := (rows.val.getD (E.P.blk j) 0).val.getLsbD (m.val * E.P.d 0 + (j - E.P.lo (E.P.blk j)))
  have : vole.mask_bits_loop ⟨0#usize, E.p.tau⟩ E.p.id E.p.even_mansour E.p.ell E.p.tau E.p.w_grind E.p.t_open rows m x
      ⦃ r => ∀ j, r.val.testBit j = (x.val.testBit j ^^ (decide (j < E.P.nD) && f j)) ⦄ := by
    refine index_loop _ (fun i (r : U128) => ∀ j, r.val.testBit j = (x.val.testBit j ^^ (decide (j < E.P.lo i) && f j))) _ _ _ _
      (by simp) (by simp [Params.lo_zero]) ?_ ?_
    · intro i it it' r hi e hr
      rw [E.p_tau] at hi
      have top := Params.lo_add_d_le hP hi
      have := E.d_le i.val
      have := Params.d_pos hP i.val
      have : m.val * E.P.d 0 ≤ 9 * 11 := Nat.mul_le_mul (by omega) (by omega)
      simp only [vole.mask_bits_loop.body, e, bind_tc_ok, Std.lift]
      step as ⟨g, hg⟩
      step as ⟨y, hy⟩
      step with depth_spec E as ⟨d0, hd0⟩
      step as ⟨s, hs⟩
      step as ⟨y1, hy1, _⟩
      step with depth_spec E as ⟨d, hd⟩
      step as ⟨o, ho, _⟩
      have ho' : o.val = 2 ^ E.P.d i.val := by
        rw [ho, hd, size, Nat.one_shiftLeft, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]
      have := Nat.two_pow_pos (E.P.d i.val)
      step as ⟨k, hk⟩
      step with columns_spec E as ⟨c, hc, _⟩
      step as ⟨z, hz, _⟩
      refine ⟨_, rfl, fun j => ?_⟩
      rw [UScalar.val_xor, Nat.testBit_xor, hr, hz, hc, Params.lo_succ hP, size, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
        UScalar.val_and, hk, ho', Nat.testBit_and, Nat.testBit_two_pow_sub_one, hy1, Nat.testBit_shiftRight, Bool.xor_assoc]
      congr 1
      by_cases c1 : j < E.P.lo i.val
      · simp [c1, c1.not_ge, show j < E.P.lo i.val + E.P.d i.val by omega]
      by_cases c2 : j < E.P.lo i.val + E.P.d i.val
      · simp only [f, Params.blk_eq hP (Nat.le_of_not_lt c1) c2, List.getD_eq_getElem _ _ (show i.val < rows.val.length by scalar_tac),
          ← hg, hs, hd0]
        simp [c1, c2, show j < 128 by omega, Nat.le_of_not_lt c1, show j - E.P.lo i.val < E.P.d i.val by omega, BitVec.getLsbD, ← hy,
          -BitVec.getLsbD_eq_getElem]
      · simp [c1, c2, show ¬ j - E.P.lo i.val < E.P.d i.val by omega]
    · intro it it' r e hr
      simp only [vole.mask_bits_loop.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, by rwa [E.p_tau, show E.P.lo E.tau = _ from Params.lo_tau hP] at hr⟩
  step with this as ⟨r, hr⟩
  refine spec_mono (new_spec r) fun g hg j hj => ?_
  rw [hg]
  refine (hr j).trans ?_
  rw [hx, size, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hn]
  by_cases c : j < E.P.nD
  · simp [c, c.not_ge, f]
  · simp [c, hj, Nat.le_of_not_lt c]

/-- `w_mask` applied to residues and high bits. -/
theorem mask_entry (a : E.C.Chal) (b : BitVec E.w) (r : Nat) (hr : r < 128) :
    (parity 128 fun l => (if l < E.P.nD then E.T.Wcrt.getD l 0 else .ofNat 128 (E.T.Mtree <<< (l - E.P.nD))).getLsbD r &&
      if l < E.P.nD then a.getLsbD l else b.getLsbD (l - E.P.nD)) = (E.C.Phi a b).val.getLsbD r := by
  have h : E.P.nD + E.w = 128 := by have := E.cases; omega
  conv_lhs => arg 1; rw [← h]
  rw [parity_add, Phi, BitVec.getLsbD_xor, getLsbD_matVec, BitVec.getLsbD_ofNat, clmul_eq_xorNat _ b.isLt, testBit_xorNat,
    decide_eq_true hr, Bool.true_and]
  refine congrArg₂ _ (parity_congr fun j hj => by simp only [hj, if_true, Bool.and_comm]) (parity_congr fun j hj => ?_)
  simp only [show ¬ E.P.nD + j < E.P.nD by omega, if_false, Nat.add_sub_cancel_left, BitVec.getLsbD_ofNat, hr, decide_true,
    Bool.true_and, BitVec.testBit_toNat]
  cases b.getLsbD j <;> simp

theorem corrections_spec {W U X : BitMatrix} {f u : Nat → Nat → Bool} (hW : Is W E.tau E.ell f) (hU : Is U 1 E.ell u)
    (hX : Is X (E.tau - 1) E.ell fun _ _ => false) :
    vole.commit_loop0 ⟨1#usize, E.p.tau⟩ W U X ⦃ r => Is r (E.tau - 1) E.ell fun i l => u 0 l ^^ f (i + 1) l ⦄ := by
  have := E.cases
  refine index_loop _ (fun k X => 1 ≤ k ∧ Is X (E.tau - 1) E.ell fun i l => false ^^ (i < k - 1 && (u 0 l ^^ f (i + 1) l))) _ _ _ _
    (by simp [E.p_tau]; omega) ⟨le_rfl, hX.congr fun _ _ _ _ => by simp⟩ ?_ ?_
  · rintro i it it' X hi e ⟨h1, hX⟩
    rw [E.p_tau] at hi
    simp only [vole.commit_loop0.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    step with xor_row_spec hX hW j i le_rfl (by omega) hi as ⟨Y, hY⟩
    step with xor_row_spec hY hU j 0#usize le_rfl (by omega) (by simp) as ⟨Z, hZ⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [show i.val + 1 - 1 = j.val + 1 by omega]
    exact hZ.next_row (fun l hl => by simp [hl, hj, show i.val - 1 + 1 = i.val by omega, Bool.xor_comm]) fun k l c => by simp [c, ← hj]
  · rintro it it' X e ⟨-, hX⟩
    simp only [vole.commit_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hX.congr fun i hi _ _ => by simp [E.p_tau, hi]⟩

theorem offsets_spec {U X : BitMatrix} {f u : Nat → Nat → Bool} (hX : Is X 312 128 f) (hU : Is U 1 128 u) :
    vole.commit_loop2 ⟨0#usize, params.N_MULT⟩ X U ⦃ r => Is r 312 128 fun e l => f e l ^^ u 0 l ⦄ := by
  have hn : params.N_MULT.val = 312 := by simp [params.N_MULT]
  refine index_loop _ (fun k X => Is X 312 128 fun e l => f e l ^^ (e < k && u 0 l)) _ _ _ _ (by simp)
    (hX.congr fun _ _ _ _ => by simp) ?_ ?_
  · intro j it it' X hj e hX
    simp only [vole.commit_loop2.body, e, bind_tc_ok]
    step with xor_row_spec hX hU j 0#usize le_rfl (by omega) (by simp) as ⟨Y, hY⟩
    exact ⟨_, rfl, hY.next_row (s := fun _ l => u 0 l) (fun m hm => by simp [hm]) fun k m c => by simp [c]⟩
  · intro it it' X e hX
    simp only [vole.commit_loop2.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hX.congr fun j hj _ _ => by simp [hn, hj]⟩

theorem residues_spec {M : BitMatrix} {g : Nat → Nat → Bool} (hM : Is M 10 E.w g) (rows : alloc.vec.Vec K) (hl : rows.val.length = E.tau)
    (n : Usize) (hn : n.val = 10) (a : Std.Array K 10#usize) :
    vole.commit_loop1 ⟨0#usize, n⟩ E.p.id E.p.even_mansour E.p.ell E.p.tau E.p.w_grind E.p.t_open M rows a
      ⦃ r => ∀ m < 10, ∀ j < 128, r.val[m]!.val.getLsbD j = if j < E.P.nD then
        (rows.val.getD (E.P.blk j) 0).val.getLsbD (m * E.P.d 0 + (j - E.P.lo (E.P.blk j))) else g m (j - E.P.nD) ⦄ := by
  have h : E.P.nD + E.w = 128 ∧ 7 ≤ E.w ∧ E.w ≤ 8 := by have := E.cases; omega
  refine spec_mono (fill_loop _ (fun m (v : K) => ∀ j < 128, v.val.getLsbD j = if j < E.P.nD then
    (rows.val.getD (E.P.blk j) 0).val.getLsbD (m * E.P.d 0 + (j - E.P.lo (E.P.blk j))) else g m (j - E.P.nD)) _ _ _ (by simp)
    (by scalar_tac) ?_ ?_) fun r hr m hm => hr.1 m (by simp) (hn ▸ hm)
  · intro m it it' x _ hm e _ _
    simp only [vole.commit_loop1.body, e, bind_tc_ok]
    step with row_bytes_spec hM m (by omega) (by omega) as ⟨s, hs, hs'⟩
    step as ⟨y, hy⟩
    step with mask_bits_spec E rows.deref (by simpa [deref_val]) y m (by omega) as ⟨v, hv⟩
    step as ⟨z, hz⟩
    refine ⟨v, fun j hj => ?_, by rw [hz]⟩
    rw [hv j hj, deref_val]
    split
    · rfl
    · have := hs' (j - E.P.nD)
      rw [getD_bits, show (j - E.P.nD) / 8 = 0 by omega, Nat.mod_eq_of_lt (by omega), decide_eq_true (by omega), Bool.true_and] at this
      rw [← this, hy]
      simp [Byte.testBit, show 0 < s.val.length by scalar_tac, BitVec.getLsbD, -BitVec.getLsbD_eq_getElem]
  · intro it it' x e
    simp [vole.commit_loop1.body, e]

theorem cmult_entry (ubar : Vector K 10) (h0 h1 : List (BitVec 10)) {m e : Nat} (hm : m < 10) (he : e < 312) :
    (((h1.getD e 0).getLsbD m ^^ (h0.getD e 0).getLsbD m) ^^
      parity 128 fun j => (E.T.F.getD e 0).getLsbD j && (ubar.getD m 0).val.getLsbD j) =
      ((E.C.cmultOf ubar h0 h1).getD m 0).getLsbD e := by
  rw [cmultOf, getD_ofFn _ _ hm, Bool.xor_comm (_ : Bool) ((h0.getD e 0).getLsbD m)]
  simp [gateRow, dot_eq_parity, he, hm, Vector.getD, -BitVec.getLsbD_eq_getElem]

theorem commit_spec (root : K) (b : Bytes 16#usize) (iv : BitVec 128) (h : Enc b.val iv) {M : BitMatrix} (uhi : BitVec (10 * E.w))
    (hM : Is M 10 E.w fun m l => uhi.getLsbD (m * E.w + l)) :
    vole.commit E.p root M b ⦃ r => let pre := preOf E iv root.val uhi
      TreeOf E r.tree iv root.val ∧ Rows r.c pre.c ∧
      Rows r.c_mult (E.C.cmultOf pre.ubar (pads E iv pre) (otherPads E iv pre)) ∧
      CorrelationOf E r.correlation pre.u (E.C.liftRows pre.Y) pre.ubar (E.C.maskShares pre.Y (E.C.gateRow (pads E iv pre))) ⦄ := by
  have hz := E.sizes
  have hc := E.cases
  have hb := E.ell_cases
  have he := E.p_ell
  have hP := E.ok
  have hl : E.P.lhat = E.ell + 10 * E.P.d 0 := rfl
  simp only [vole.commit, E.tables, Std.lift, bind_tc_ok]
  step with tree_expand_spec E root b iv h as ⟨t, ht⟩
  have hs : t.seeds.val.length = E.P.L := by simpa [E.length_flat, E.first_tau] using congrArg List.length ht.leaves.seeds
  step with convert_spec E t.seeds.deref (by simpa [deref_val]) b iv h as ⟨U, X, hU, hX⟩
  generalize hR : E.C.streams iv (leavesOf E iv root.val) = R
  have shape : E.C.Shape R := hR ▸ shaped_streams ..
  have bit {i j r} (hi : i < E.tau) (hj : j < E.P.N i) (hr : r < E.P.lhat) :
      streamBit E t.seeds.deref.val iv i j r = (E.C.ent R i j).getLsbD r := by
    have := congrArg (·.getD (E.first i + j) (0 : K).val) ht.leaves.seeds
    erw [List.getD_map, List.getD_map (d := (0, 0)) (f := Prod.fst), E.getD_flat _ _ hi hj] at this
    rw [← hR, leavesOf, Ctx.ent, streams_leaves, range_map_getD _ _ hi, range_map_getD _ _ hj, stream, getLsbD_prg, streamBit,
      deref_val, this]
    simp [hr]
  have sum {i r} (hi : i < E.tau) (hr : r < E.P.lhat) : U.entry i r = (E.C.uOf R i).getLsbD r := by
    rw [hU.entry i hi r (by omega), uOf, getLsbD_bvSum]
    exact parity_congr fun j hj => bit hi hj hr
  replace hU : Is U E.tau (128 * E.blocks) U.entry := ⟨hU.rows, hU.lanes, fun _ _ _ _ => rfl⟩
  generalize hpre : preOf E iv root.val uhi = pre
  rw [preOf, hR] at hpre
  replace hX : ColsOf E X pre.Y := ⟨hX.rows, hX.lanes, fun j hj r hr => by
    rw [hX.entry j hj r (by omega), ← hpre, signerPre_Y hP shape, sCols_getD _ hj, vOf, getLsbD_bvSum]
    exact parity_congr fun k hk => by rw [bit (Params.blk_lt hP hj) hk hr]; split <;> simp [*]⟩
  step with slice_lanes_spec hU 0#usize E.p.ell (by omega) as ⟨W, hW⟩
  replace hW : Is W E.tau E.ell fun i l => (E.C.uOf R i).getLsbD l := by
    rw [show E.p.ell.val - 0 = E.ell from he] at hW
    exact hW.congr fun i hi l hl => by simpa using sum hi (show l < _ by omega)
  step with row_bytes_spec hW 0#usize (by simp; omega) (by omega) as ⟨s, hs, hs'⟩
  step with matrix_from_bytes_spec 1#usize E.p.ell s (by simp [hs, he]) as ⟨u, hu⟩
  replace hu : Is u 1 E.ell fun _ l => pre.u.getLsbD l := by
    rw [he] at hu
    exact hu.congr fun r hr l hl => by
      rw [Nat.lt_one_iff.1 hr, Nat.mul_zero, Nat.zero_add, hs', ← hpre, signerPre_u hP shape, BitVec.getLsbD_setWidth]
  have := E.p_tau
  have : 1 ≤ E.p.tau.val := by omega
  step as ⟨n, hn⟩
  have h0 : BitMatrix.zero n E.p.ell ⦃ c => Is c (E.tau - 1) E.ell fun _ _ => false ⦄ := by
    rw [BitMatrix.zero, spec_ok, he, show n.val = E.tau - 1 by omega]; exact Is.ofFn ..
  step with h0 as ⟨c, hc⟩
  step with corrections_spec E hW hu hc as ⟨c, hc⟩
  step as ⟨k, hk⟩
  step with slice_lanes_spec hU E.p.ell k (by omega) as ⟨A, hA⟩
  rw [show k.val - E.p.ell.val = 128 by omega] at hA
  step with to_elements_spec hA (by omega) as ⟨rows, hrows⟩
  step as ⟨z, hz'⟩
  step as ⟨ten, hten⟩
  step with residues_spec E hM rows (by simp [hrows]) ten hten as ⟨res, hres⟩
  step with from_elements_spec as ⟨B, hB⟩
  step with transpose_spec hB as ⟨B', hB'⟩
  step with mix_rows_spec hB' E.w_mask as ⟨V, hV⟩
  replace hV : Is V 128 10 fun r m => (pre.ubar.getD m 0).val.getLsbD r := by
    rw [Array.length_to_slice] at hV
    refine hV.congr fun r hr m (hm : m < 10) => ?_
    rw [← hpre, signerPre_ubar hP shape, getD_ofFn _ _ hm, ← mask_entry E _ _ r hr]
    refine parity_congr fun l hl => congrArg _ ?_
    rw [Array.val_to_slice, List.getD_eq_getElem _ _ (by simpa), bang, hres m hm l hl]
    split
    · rename_i c
      have hi := Params.blk_lt hP c
      have := Params.lo_blk_le hP l
      have := Params.sub_lo_blk_lt hP l
      have := E.P.d_le_d0 (E.P.blk l)
      have : (m + 1) * E.P.d 0 ≤ 10 * E.P.d 0 := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul] at this
      rw [hrows, getD_tab _ _ _ hi, getLsbD_bvOfFn, he, sum hi (by omega), ulow, getLsbD_concatBlocks, BitVec.testBit_toNat,
        BitVec.getLsbD_extractLsb', decide_eq_true c, decide_eq_true (by omega), decide_eq_true (by omega), Nat.add_assoc]
      rfl
    · rw [BitVec.getLsbD_extractLsb', decide_eq_true (show _ < E.w by omega)]; rfl
  step with gate_labels_spec E hX as ⟨L, hL⟩
  step with gate_hashes_spec E b iv h _ (by simp [labels]) hL as ⟨H, hH⟩
  step with slice_lanes_spec hu 0#usize 128#usize (by simp; omega) as ⟨O, hO⟩
  step with offsets_spec hL hO as ⟨L', hL'⟩
  step with gate_hashes_spec E b iv h ((E.C.labels pre.Y).map (· ^^^ pre.u.setWidth 128)) (by simp [labels])
    (hL'.congr fun e he l hl => by
      have : e < (E.C.labels pre.Y).length := by simpa [labels]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this, hl, -BitVec.getLsbD_eq_getElem]) as ⟨H', hH'⟩
  step with matrix_xor_spec hH' hH as ⟨S, hS⟩
  step with mix_rows_spec hV E.f as ⟨F, hF⟩
  step with matrix_xor_spec hS hF as ⟨S', hS'⟩
  step with transpose_spec hS' as ⟨Z, hZ⟩
  step with lift_spec E hX (E.C.gateRow (pads E iv pre)) (hH.congr fun e he m _ => by simp [gateRow, pads, he]) as ⟨v, vbar, hv, hv'⟩
  step with masks_from_lanes_spec hV as ⟨a, ha⟩
  refine ⟨ht, hc.congr fun i hi l hl => ?_, hZ.congr fun m hm e he => ?_, hu.congr fun r hr l _ => ?_, hv, ?_, hv'⟩
  · rw [← hpre, signerPre_u hP shape, signerPre_c hP shape, getD_ofFn _ _ hi]
    simp [hl, -BitVec.getLsbD_eq_getElem]
  · exact cmult_entry E _ _ _ hm he
  · rw [Nat.lt_one_iff.1 hr]; rfl
  · refine list_ext (by simp) fun j hj => ?_
    rw [ha, tab_bang _ hj]
    exact congrArg GF.mk (eq_bvOfFn fun _ _ => by simp [Vector.getD, hj]).symm

theorem correlation_hash_spec {c u V ubar vbar} (hc : CorrelationOf E c u V ubar vbar) (b : Bytes 136#usize) (ch : E.C.Ch1)
    (h : Enc b.val ch) : c.hash b ⦃ r => r.u.val = (E.C.voleHash ch (E.C.bitsToField u) ubar).toList ∧
      r.v.val = (E.C.voleHash ch V vbar).toList ⦄ := by
  have hz := E.sizes
  have hl : c.v.val.length = E.ell := by simp [hc.v]
  have : vole.Correlation.hash_loop ⟨0#usize, c.v.len⟩ c.u (alloc.vec.Vec.with_capacity K c.v.len)
      ⦃ r => r.val = (E.C.bitsToField u).toList ⦄ := by
    refine index_loop _ (fun k (r : alloc.vec.Vec K) => r.val = tab k fun i => .ofBool (u.getLsbD i)) _ _ _ _ (by simp)
      (by simp [alloc.vec.Vec.with_capacity, tab]) ?_ ?_
    · intro i it it' r hi e hr
      have hi : i.val < E.ell := by simpa [hl] using hi
      have : r.val.length = i.val := by simp [hr]
      simp only [vole.Correlation.hash_loop.body, e, bind_tc_ok]
      step with get_spec hc.u 0#usize i (by simp) hi as ⟨x, hx⟩
      step*
      refine ⟨_, rfl, ?_⟩
      simp only [*, tab, List.range_succ, List.map_append, List.map_singleton]
      rfl
    · intro it it' r e hr
      simp only [vole.Correlation.hash_loop.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, hr.trans (List.ext_getElem (by simp [hl]) fun i _ _ => by simp [bitsToField, tab, -BitVec.getLsbD_eq_getElem])⟩
  unfold vole.Correlation.hash
  step with this as ⟨w, hw⟩
  step with vole_hash_spec E b ch h w.deref _ ((deref_val _).trans hw) _ _ hc.u_bar as ⟨x, hx⟩
  step with vole_hash_spec E b ch h c.v.deref _ ((deref_val _).trans hc.v) _ _ hc.v_bar as ⟨y, hy⟩
  simp [Std.lift, ct.wipe, faest.tf_core.gf128.Gf128.Insts.CoreDefaultDefault, gf128.Gf128.Insts.CoreDefaultDefault.default]
  exact (spec_ok _).2 ⟨hx, hy⟩

end FaestRefine
