import FaestRefine.Proof.LiftHash
/-! vole.rs: the shares of the masks modulo the M_i -/
namespace FaestRefine.Lift
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits
variable (E : Env)
variable {R : BitMatrix} {Y : E.C.Cols}

theorem xorNat_shift (n : Nat) (f : Nat → Nat) :
    xorNat (n + 1) (fun t => f t <<< t) = xorNat n (fun t => f (t + 1) <<< t) <<< 1 ^^^ f 0 := by
  induction n with
  | zero => simp [xorNat_succ]
  | succ n ih => rw [xorNat_succ, ih, xorNat_succ, Nat.shiftLeft_xor_distrib, Nat.shiftLeft_add]; ac_rfl

/-- Multiplication by `x` modulo a polynomial of degree `d + 1`. -/
theorem times_x {r m d : Nat} (hr : r < 2 ^ (d + 1)) (h1 : 2 ^ (d + 1) ≤ m) (h2 : m < 2 ^ (d + 2)) :
    let s := r <<< 1 ^^^ if r >>> d = 1 then m else 0
    s < 2 ^ (d + 1) ∧ Cong m s (r <<< 1) := by
  have := Nat.two_pow_pos d
  simp only [Nat.shiftRight_eq_div_pow]
  split <;> rename_i c
  · have := (Nat.le_div_iff_mul_le this).1 c.ge
    refine ⟨xor_lt_of_same_log ?_ ?_ h1 h2, by simpa using (Cong.refl m (r <<< 1)).xor (Cong.mul_self 1 m)⟩ <;>
      rw [Nat.shiftLeft_eq] <;> omega
  · have : r / 2 ^ d < 2 := (Nat.div_lt_iff_lt_mul this).2 (by omega)
    have := (Nat.div_lt_iff_lt_mul (x := r) (y := 1) ‹0 < 2 ^ d›).1 (by omega)
    exact ⟨by rw [Nat.xor_zero, Nat.shiftLeft_eq]; omega, by simpa using Cong.refl ..⟩

@[local step] theorem mask_spec (b : Bool) : ct.mask b ⦃ r => r.val = if b then 2 ^ 64 - 1 else 0 ⦄ := by
  cases b <;> simp [ct.mask] <;> rfl

theorem residue_spec (moduli : alloc.vec.Vec U16) (rows : Std.Array U128 11#usize) (i start depth : Usize) {m d : Nat}
    (hi : i.val < moduli.val.length) (hm : moduli.val[i.val]!.val = m) (hd : depth.val = d + 1) (hd' : d ≤ 10) (hs : start.val < 128)
    (h1 : 2 ^ (d + 1) ≤ m) (h2 : m < 2 ^ (d + 2)) :
    vole.mask_residues_loop1_loop0 ⟨0#usize, depth⟩ moduli rows i start depth 0#u64
      ⦃ r => r.val = pmod (xorNat (d + 1) fun t => (rows.val[t]!.val >>> start.val % 2 ^ (d + 1)) <<< t) m ⦄ := by
  refine index_loop _ (fun k (r : U64) => r.val < 2 ^ (d + 1) ∧
    Cong m r.val (xorNat k fun t => (rows.val[d + 1 - k + t]!.val >>> start.val % 2 ^ (d + 1)) <<< t)) _ _ _ _ (by simp)
    ⟨by simp, Cong.refl ..⟩ ?_ ?_
  · rintro k it it' r hk e ⟨hr, hc⟩
    simp only [vole.mask_residues_loop1_loop0.body, e, bind_tc_ok, Std.lift]
    step*
    have big : 2 ^ (d + 2) ≤ 2 ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
    have size : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
    have e1 : i1.val = r.val <<< 1 := by rw [i1_post, Nat.shiftLeft_eq, size]; omega
    have e2 : m &&& i6.val = if r.val >>> d = 1 then m else 0 := by
      rw [i6_post, show d = i4.val by omega, ← i5_post]
      simp only [UScalar.eq_equiv, decide_eq_true_eq, show (1#u64).val = 1 from rfl]
      split
      exacts [Nat.and_two_pow_sub_one_of_lt_two_pow (by omega), Nat.and_zero _]
    have e3 : i13.val = 2 ^ (d + 1) - 1 := by
      rw [i13_post, i12_post, hd, Nat.one_shiftLeft, size, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨t1, t2⟩ := times_x hr h1 h2
    refine ⟨_, rfl, ?_⟩
    simp only [UScalar.val_xor, UScalar.val_and, core.convert.num.FromU64U16.from_val_eq, UScalar.cast_val_eq, i2_post, bang, hm,
      e1, e2, e3, Nat.and_two_pow_sub_one_eq_mod, i10_post, i9_post, xorNat_shift]
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (show d + 1 ≤ UScalarTy.U64.numBits by simp; omega))]
    refine ⟨Nat.xor_lt_two_pow t1 (Nat.mod_lt _ (Nat.two_pow_pos _)), .xor (t2.trans (.shiftLeft 1 ?_)) (.of_eq ?_)⟩
    · simpa only [show ∀ t, d + 1 - (k.val + 1) + (t + 1) = d + 1 - k.val + t by omega] using hc
    · rw [show d + 1 - (k.val + 1) + 0 = i8.val by omega]
  · rintro it it' r e ⟨hr, hc⟩
    have h0 : m ≠ 0 := by have := Nat.two_pow_pos (d + 1); omega
    simp only [vole.mask_residues_loop1_loop0.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, (pmod_unique h0 ?_ (by rwa [(Nat.log2_eq_iff h0).2 ⟨h1, h2⟩])).symm⟩
    simpa only [hd, Nat.sub_self, Nat.zero_add] using hc.symm

theorem mask_rows_spec (h : Is R (10 * E.P.d 0) E.P.nD fun r => (E.C.row Y (E.ell + r)).getLsbD) (m n : Usize) (hm : m.val < 10)
    (hn : n.val = E.P.d 0) (rows : Std.Array U128 11#usize) :
    vole.mask_residues_loop0 ⟨0#usize, n⟩ E.p R m rows
      ⦃ r => ∀ t < E.P.d 0, r.val[t]!.val = (E.C.row Y (E.ell + m.val * E.P.d 0 + t)).toNat ⦄ := by
  have := E.sizes
  refine spec_mono (fill_loop _ (fun t (v : U128) => v.val = (E.C.row Y (E.ell + m.val * E.P.d 0 + t)).toNat) _ _ _ (by simp)
    (by scalar_tac) ?_ ?_) fun r hr j hj => hr.1 j (by simp) (hn ▸ hj)
  · intro t it it' x _ ht e _ _
    have : m.val * E.P.d 0 ≤ 9 * E.P.d 0 := Nat.mul_le_mul_right _ (by omega)
    simp only [vole.mask_residues_loop0.body, e, bind_tc_ok]
    step with depth_spec as ⟨d, hd⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step with row_bytes_spec h as ⟨s, hl, hs⟩
    step*
    refine ⟨i3, ?_, by rw [a1_post]⟩
    have : i3.bv = (E.C.row Y (E.ell + b.val)).setWidth 128 := by
      rw [i3_post, g_post, bang, a_post, tab_bang _ (by omega)]
      refine bv_ext fun l hl => ?_
      rw [getLsbD_ofBits, List.drop_zero, hs, BitVec.getLsbD_setWidth, row, getLsbD_bvOfFn]
      simp
    refine (congrArg BitVec.toNat this).trans ?_
    rw [BitVec.toNat_setWidth_of_le (by show E.P.nD ≤ 128; omega), hb, ha, hd, Nat.add_assoc]
  · intro it it' x e
    simp [vole.mask_residues_loop0.body, e]

theorem mask_residues_spec (h : Is R (10 * E.P.d 0) E.P.nD fun r => (E.C.row Y (E.ell + r)).getLsbD) (m : Usize) (hm : m.val < 10) :
    vole.mask_residues E.p R m ⦃ r => ∀ j < E.P.nD, r.val.getLsbD j = (E.C.treeShare Y m.val).getLsbD j ⦄ := by
  let f i := pmod (xorNat (E.P.d i) fun t => E.C.idx (E.C.row Y (E.ell + m.val * E.P.d 0 + t)) i <<< t) (E.T.Mi i)
  have hP := E.ok
  have := E.sizes
  unfold vole.mask_residues
  step with tables_spec as ⟨t, ht⟩
  step with depth_spec as ⟨n, hn⟩
  step with mask_rows_spec E h as ⟨rows, hrows⟩
  have : vole.mask_residues_loop1 ⟨0#usize, E.p.tau⟩ E.p.id E.p.even_mansour E.p.ell E.p.tau E.p.w_grind E.p.t_open t.moduli rows 0#u128
      ⦃ r => ∀ j, r.val.testBit j = (decide (j < E.P.nD) && (f (E.P.blk j)).testBit (j - E.P.lo (E.P.blk j))) ⦄ := by
    refine index_loop _ (fun i (r : U128) => ∀ j,
      r.val.testBit j = (decide (j < E.P.lo i) && (f (E.P.blk j)).testBit (j - E.P.lo (E.P.blk j)))) _ _ _ _ (by simp)
      (by simp [Params.lo_zero]) ?_ ?_
    · intro i it it' r hi e hr
      rw [E.p_tau] at hi
      have top := Params.lo_add_d_le hP hi
      have := E.P.d_le_d0 i.val
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (Params.d_pos hP i.val)
      have deg := E.deg _ hi
      have hl : t.moduli.val.length = E.tau := by simpa [tab, ← ht] using congrArg List.length E.moduli
      have hM : t.moduli.val[i.val]!.val = E.T.Mi i.val := by
        rw [← tab_bang E.T.Mi hi, ← E.moduli, ← ht]; simp [hl, hi]
      simp only [vole.mask_residues_loop1.body, e, bind_tc_ok, Std.lift]
      step with columns_spec E as ⟨c, hc, _⟩
      step with depth_spec E as ⟨k, hk⟩
      step with residue_spec (d := d) (hm := hM) (h1 := hd ▸ deg.1) (h2 := (hd ▸ deg.2 : _ < 2 ^ (d + 1 + 1))) as ⟨x, hx⟩
      step as ⟨y, hy, _⟩
      have hf : x.val = f i.val := by
        rw [hx, ← hd, hc]
        refine congrArg (pmod · _) (xorNat_congr fun t ht => ?_)
        rw [hrows t (by omega), idx, BitVec.extractLsb'_toNat]
      have hlt : f i.val < 2 ^ E.P.d i.val := by
        have h0 : E.T.Mi i.val ≠ 0 := by have := Nat.two_pow_pos (E.P.d i.val); omega
        exact (Nat.log2_eq_iff h0).2 deg ▸ pmod_lt h0 _
      refine ⟨_, rfl, fun j => ?_⟩
      rw [UScalar.val_xor, Nat.testBit_xor, hr, hy, core.convert.num.FromU128U64.from_val_eq, hf, hc, Params.lo_succ hP,
        show U128.size = 2 ^ 128 by simp [U128.size, U128.numBits], Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
      by_cases c1 : j < E.P.lo i.val
      · simp [c1, c1.not_ge, show j < E.P.lo i.val + E.P.d i.val by omega]
      by_cases c2 : j < E.P.lo i.val + E.P.d i.val
      · simp [c1, c2, Params.blk_eq hP (Nat.le_of_not_lt c1) c2, show j < 128 by omega, Nat.le_of_not_lt c1]
      · simp [c1, c2, Nat.testBit_lt_two_pow (hlt.trans_le (Nat.pow_le_pow_right (by omega)
          (show E.P.d i.val ≤ j - E.P.lo i.val by omega)))]
    · intro it it' r e hr
      simp only [vole.mask_residues_loop1.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, by rwa [E.p_tau, show E.P.lo E.tau = _ from Params.lo_tau hP] at hr⟩
  step with this as ⟨r, hr⟩
  refine spec_mono (new_spec r) fun g hg j hj => ?_
  rw [hg, treeShare, getLsbD_concatBlocks]
  refine (hr j).trans ?_
  simp [f, show E.P.blk j < E.tau from Params.blk_lt hP hj]

end FaestRefine.Lift
