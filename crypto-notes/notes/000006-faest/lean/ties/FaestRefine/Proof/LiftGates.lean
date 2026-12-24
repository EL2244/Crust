import FaestRefine.Proof.LiftHash
import Faest.Proof.VoleCols
/-! vole.rs: the gates -/
namespace FaestRefine.Lift
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits
variable (E : Env)
variable {M : BitMatrix} {Y : E.C.Cols}

theorem slice_cols_spec (h : ColsOf E M Y) (x y : Usize) (hy : y.val ≤ E.P.lhat) :
    M.slice_lanes ⟨x, y⟩ ⦃ r => Is r E.P.nD (y.val - x.val) fun j l => (Y.getD j 0).getLsbD (x.val + l) ⦄ :=
  spec_mono (slice_lanes_spec ⟨h.rows, h.lanes, fun _ _ _ _ => rfl⟩ x y (by have := E.sizes; omega))
    fun _ hr => hr.congr fun j hj l hl => h.entry j hj _ (by omega)

theorem _root_.FaestRefine.gate_labels_spec (h : ColsOf E M Y) :
    vole.gate_labels E.p M ⦃ r => Is r 312 128 fun e => ((E.C.labels Y).getD e 0).getLsbD ⦄ := by
  have : 128 ≤ E.P.lhat := by have := E.sizes; unfold Params.lhat; dsimp only; omega
  unfold vole.gate_labels
  step with slice_cols_spec E h as ⟨A, hA⟩
  step with tables_spec as ⟨t, ht⟩
  refine spec_mono (mix_rows_spec hA (ht ▸ E.g)) fun r hr => hr.congr fun e he l (hl : l < 128) => ?_
  have : (E.C.labels Y).getD e 0 = matVec (Y.map (·.setWidth 128)) (E.T.G.getD e 0) := by
    simp [labels, Vector.getD, he]
  rw [this, getLsbD_matVec]
  exact parity_congr fun j _ => by rw [getD_map_setWidth, BitVec.getLsbD_setWidth]; simp [hl]

theorem gate_input_spec {f : Nat → BitVec 128} (h : Is M 312 128 fun e => (f e).getLsbD) (e : Usize) (he : e.val < 312) :
    vole.gate_input M e ⦃ a => bits a.val = toBits (BitVec.ofNat 32 e.val) ++ toBits (f e.val) ++ toBits (BitVec.ofNat 8 5) ⦄ := by
  unfold vole.gate_input
  step*
  step with row_bytes_spec h as ⟨row, hl, hrow⟩
  step*
  have la : a.val.length = 4 := a.property
  have lr : row.val.length = 16 := hl
  have : (index_mut_back1 s5).val = a.val ++ row.val ++ [5#u8] := by
    rw [s3_post2, s_post2, s5_post, s2_post, s1_post]
    simp [List.setSlice!, la, lr, hash.GATE, List.take_append, List.drop_append, List.take_of_length_le, List.drop_of_length_le]
  have hr : bits row.val = toBits (f e.val) := by
    rw [← Faest.toBits_ofBits (n := 128) (l := bits _) (by simp [lr])]
    exact congrArg _ (bv_ext fun l hl => by rw [getLsbD_ofBits, hrow]; simp [hl])
  have hi : i.bv = BitVec.ofNat 32 e.val := BitVec.eq_of_toNat_eq (by simp [i_post])
  rw [this, bits_append, bits_append, hr, a_post, to_le _ rfl, hi]
  rfl

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

theorem length_pairs {f : Nat → List U8} (h : ∀ i, (f i).length = 2) (n : Nat) : ((List.range n).flatMap f).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, ih, h, -List.length_flatMap]; omega
theorem getD_pairs {f : Nat → List U8} (h : ∀ i, (f i).length = 2) {n r l : Nat} (hr : r < n) (hl : l < 16) :
    (bits ((List.range n).flatMap f)).getD (16 * r + l) false = (bits (f r)).getD l false := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hr
  have := length_pairs h r
  rw [Nat.add_assoc, List.range_add, Nat.add_comm k, List.range_add, List.flatMap_append, bits_append, List.getD_append_right _ _ _ _ (by simp only [length_bits]; omega)]
  simp [this, h, List.getElem?_append_left, hl, show 16 * r + l - 8 * (2 * r) = l by omega]

theorem absorb8_spec (p : Bits) (data : Std.Array (Slice U8) 8#usize) (y : Std.Array (Bytes 21#usize) 8#usize)
    (h : data.val = tab 8 fun i => y.val[i]!.to_slice) :
    shake.ShakeTimes8.absorb (RATE := 168#usize) ⟨.replicate 8 p⟩ data
      ⦃ s back => back = id ∧ ∀ i < 8, s.inputs.getD i [] = p ++ bits y.val[i]!.val ⦄ := by
  have hl : ∀ a ∈ data.val, a.length = 21 := fun a ha => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 (h ▸ ha); simp
  rw [shake.ShakeTimes8.absorb, if_pos fun a ha b hb => (hl a ha).trans (hl b hb).symm, spec_ok]
  refine ⟨rfl, fun i hi => ?_⟩
  rw [List.getD_eq_getElem _ _ (by simp [h, tab, hi]), List.getElem_zipWith, List.getElem_replicate]
  simp only [h, tab, List.getElem_map, List.getElem_range, Array.val_to_slice]
theorem finish8_spec (s : shake.ShakeTimes8 168#usize) :
    s.finish 2#usize ⦃ r => ∀ i < 8, r.val[i]!.val = output (s.inputs.getD i []) 0 2 ⦄ := by
  rw [shake.ShakeTimes8.finish, if_pos (by simp), spec_ok]
  intro i hi
  rw [getElem!_pos _ _ (by simpa)]
  simp

theorem gate_group_spec {f : Nat → BitVec 128} (h : Is M 312 128 fun e => (f e).getLsbD) (g : Usize) (hg : g.val < 39)
    (inputs : Std.Array (Bytes 21#usize) 8#usize) :
    vole.gate_hashes_loop0_loop0 ⟨0#usize, 8#usize⟩ M inputs g ⦃ r => ∀ i < 8, bits r.val[i]!.val =
      toBits (BitVec.ofNat 32 (8 * g.val + i)) ++ toBits (f (8 * g.val + i)) ++ toBits (BitVec.ofNat 8 5) ⦄ := by
  refine spec_mono (fill_loop _ (fun i (a : Bytes 21#usize) => bits a.val =
      toBits (BitVec.ofNat 32 (8 * g.val + i)) ++ toBits (f (8 * g.val + i)) ++ toBits (BitVec.ofNat 8 5)) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr j hj => hr.1 j (by simp) hj
  · intro i it it' x _ hi e _ _
    simp only [vole.gate_hashes_loop0_loop0.body, e, bind_tc_ok]
    step*
    step with gate_input_spec h as ⟨a, ha⟩
    step as ⟨y, hy⟩
    exact ⟨a, by rwa [i2_post, i1_post] at ha, by rw [hy]⟩
  · intro it it' x e
    simp [vole.gate_hashes_loop0_loop0.body, e]

theorem gate_outputs_spec (v : alloc.vec.Vec U8) (hv : v.val.length ≤ 624) (hashes : Std.Array (Bytes 2#usize) 8#usize) :
    vole.gate_hashes_loop0_loop1 ⟨0#usize, 8#usize⟩ v hashes
      ⦃ r => r.val = v.val ++ (List.range 8).flatMap fun i => hashes.val[i]!.val ⦄ := by
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => r.val = v.val ++ (List.range k).flatMap fun i => hashes.val[i]!.val)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e hx
    simp only [vole.gate_hashes_loop0_loop1.body, e, bind_tc_ok]
    have := length_pairs (f := fun i => hashes.val[i]!.val) (fun i => by simp) i.val
    step*
    step with Basic.extend_spec as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    rw [hy, hx, List.range_succ, List.flatMap_append, List.append_assoc, s_post, a_post, bang]
    simp
  · intro it it' x e hx
    simpa [vole.gate_hashes_loop0_loop1.body, e] using hx

theorem _root_.FaestRefine.gate_hashes_spec (b : Bytes 16#usize) (iv : BitVec 128) (h : Enc b.val iv) (labels : List E.C.Key) (hl : labels.length = 312)
    (hM : Is M 312 128 fun e => (labels.getD e 0).getLsbD) :
    vole.gate_hashes b M ⦃ r => Is r 312 10 fun e => ((gateHashes E iv labels).getD e 0).getLsbD ⦄ := by
  let out e := output (E.C.h5Input iv e (labels.getD e 0) ++ toBits (BitVec.ofNat 8 5)) 0 2
  have ho : ∀ e, (out e).length = 2 := fun _ => length_output ..
  unfold vole.gate_hashes
  simp only [shake.Shake.new, shake.Shake.absorb, params.N_MULT, Std.lift, bind_tc_ok, UScalar.ofNatCore_val_eq, if_true]
  step*
  have : vole.gate_hashes_loop0 ⟨0#usize, i1⟩ M ⟨toBits iv⟩ (alloc.vec.Vec.with_capacity U8 i)
      (Array.repeat 8#usize (Array.repeat 21#usize 0#u8)) ⦃ r => r.val = (List.range 312).flatMap out ⦄ := by
    refine index_loop _ (fun k (s : alloc.vec.Vec U8 × _) => s.1.val = (List.range (8 * k)).flatMap out) _ _ _ _ (by simp)
      (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
    · rintro g it it' ⟨v, x⟩ hg e (hv : v.val = _)
      simp only [vole.gate_hashes_loop0.body, e, bind_tc_ok, shake.Shake.times8]
      step with gate_group_spec hM as ⟨y, hy⟩
      step*
      step with absorb8_spec (y := y) as ⟨st, back, hb, hst⟩
      · simp only [Array.make, Array.from_val, bang, *]; rfl
      step with finish8_spec as ⟨hashes, hh⟩
      step with gate_outputs_spec as ⟨w, hw⟩
      · rw [hv, length_pairs ho]; scalar_tac
      refine ⟨_, rfl, hw.trans ?_⟩
      rw [hv, Nat.mul_succ, List.range_add, List.flatMap_append, List.flatMap_map]
      refine congrArg _ (List.flatMap_congr fun j hj => ?_)
      have hj := List.mem_range.1 hj
      rw [hh j hj, hb, id_eq st, hst j hj, hy j hj]
      simp only [out, h5Input, List.append_assoc]
    · rintro it it' ⟨v, x⟩ e hx
      simpa [vole.gate_hashes_loop0.body, e, i1_post] using hx
  rw [id, List.nil_append, Array.val_to_slice, h]
  step with this as ⟨v, hv⟩
  step as ⟨n, hn⟩
  replace hv : v.deref.val = (List.range 312).flatMap out := (deref_val v).trans hv
  refine spec_mono (matrix_from_bytes_spec _ _ _ (by rw [Slice.length, hv, length_pairs ho, hn]; rfl)) fun r hr => ?_
  rw [hn] at hr
  refine hr.congr fun e (he : e < 312) l hl => ?_
  have : (gateHashes E iv labels).getD e 0 = xof .H5 (E.C.h5Input iv e (labels.getD e 0)) 10 :=
    getD_zipIdx_map _ _ _ (by omega) 0 0
  rw [this, xof, getLsbD_ofBits, ← take_shake128 _ (show 10 ≤ 16 by omega)]
  rw [hv, getD_pairs ho he (by omega), bits_output _ (d := 16) (by omega)]
  simp [hl, List.getElem?_take, show l < 16 by omega, domain]

end FaestRefine.Lift
