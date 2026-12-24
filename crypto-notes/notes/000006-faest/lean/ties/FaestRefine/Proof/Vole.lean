import FaestRefine.Proof.Convert
import FaestRefine.Proof.Lift
import Faest.Proof.TreeLeaves
/-! vole.rs: VOLEReconstruct -/
namespace FaestRefine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits
variable (E : Env)
variable {δ : E.C.Chal} {S U M N X : BitMatrix} {W : Nat} {u v g : Nat → Nat → Bool}

/-- What is added to a column: the sum of its vector's streams and the correction, if its challenge bit is set. -/
def shift (δ : E.C.Chal) (u g : Nat → Nat → Bool) (j r : Nat) : Bool :=
  δ.getLsbD j && (u (E.P.blk j) r ^^ (0 < E.P.blk j && r < E.ell && g (E.P.blk j - 1) r))
/-- The columns before `k` are shifted. -/
abbrev Shifted (δ : E.C.Chal) (W : Nat) (u v g : Nat → Nat → Bool) (k : Nat) (X : BitMatrix) : Prop :=
  Is X E.P.nD W fun j r => v j r ^^ (j < k && shift E δ u g j r)

/-- Row `j` takes its term, and the other rows stay. -/
theorem Is.next_row {a j : Nat} {f s : Nat → Nat → Bool} (h : Is X a W f) (hj : ∀ r < W, f j r = (v j r ^^ s j r))
    (hk : ∀ k r, k ≠ j → f k r = (v k r ^^ (k < j && s k r))) : Is X a W fun k r => v k r ^^ (k < j + 1 && s k r) :=
  h.congr fun k _ r hr => by
    by_cases c : k = j
    · simp [c, hj r hr]
    · rw [hk k r c, decide_eq_decide.2 (show k < j ↔ k < j + 1 by omega)]

section columns
variable (hS : Is S E.P.nD 1 fun j _ => δ.getLsbD j) (hU : Is U E.tau W u) (hM : Is M (E.tau - 1) E.ell g) (hW : E.ell ≤ W)
include hS hU hM hW

theorem shift_vector_spec (i a b : Usize) (hi : i.val < E.tau) (ha : a.val = E.P.lo i.val) (hb : b.val = E.P.lo i.val + E.P.d i.val)
    (hX : Shifted E δ W u v g a.val X) :
    vole.reconstruct_loop0_loop0 ⟨a, b⟩ M S U X i ⦃ r => Shifted E δ W u v g b.val r ⦄ := by
  refine index_loop _ (fun k X => a.val ≤ k ∧ Shifted E δ W u v g k X) _ _ _ _ (by omega) ⟨le_rfl, hX⟩ ?_ ?_
  · rintro j it it' X hj e ⟨ha', hX⟩
    have hn : j.val < E.P.nD := by have := Params.lo_add_d_le E.ok hi; omega
    have hk : E.P.blk j.val = i.val := Params.blk_eq E.ok (by omega) (by omega)
    simp only [vole.reconstruct_loop0_loop0.body, e, bind_tc_ok]
    step with get_spec hS j 0#usize hn (by simp) as ⟨s, hs⟩
    split
    · step with xor_row_spec hX hU j i le_rfl hn hi as ⟨Y, hY⟩
      split
      · step as ⟨i', hi'⟩
        step with xor_row_spec hY hM j i' hW hn (by scalar_tac) as ⟨Z, hZ⟩
        exact ⟨_, rfl, by omega, hZ.next_row (fun r hr => by
          rw [shift, hk, ← hs]; simp [‹s = true›, hr, hi', show 0 < i.val by scalar_tac]) fun k r c => by simp [c]⟩
      · exact ⟨_, rfl, by omega, hY.next_row (fun r hr => by
          rw [shift, hk, ← hs]; simp [‹s = true›, hr, show ¬ 0 < i.val by scalar_tac]) fun k r c => by simp [c]⟩
    · exact ⟨_, rfl, by omega, hX.next_row (fun r hr => by rw [shift, ← hs]; simp [‹¬ s = true›]) fun _ _ _ => rfl⟩
  · rintro it it' X e ⟨-, hX⟩
    simpa [vole.reconstruct_loop0_loop0.body, e] using hX

theorem shift_columns_spec (hX : Is X E.P.nD W v) :
    vole.reconstruct_loop0 ⟨0#usize, E.p.tau⟩ E.p.id E.p.even_mansour E.p.ell E.p.tau E.p.w_grind E.p.t_open M S U X
      ⦃ r => Is r E.P.nD W fun j r => v j r ^^ shift E δ u g j r ⦄ := by
  refine index_loop _ (fun i X => Shifted E δ W u v g (E.P.lo i) X) _ _ _ _ (by simp)
    (hX.congr fun _ _ _ _ => by simp [Params.lo_zero]) ?_ ?_
  · intro i it it' X hi e hX
    rw [E.p_tau] at hi
    simp only [vole.reconstruct_loop0.body, e, bind_tc_ok]
    step with columns_spec E i hi as ⟨r, ha, hb⟩
    step with shift_vector_spec E hS hU hM hW i r.start r.end hi ha hb (ha ▸ hX) as ⟨Y, hY⟩
    exact ⟨_, rfl, by rwa [Params.lo_succ E.ok, ← hb]⟩
  · intro it it' X e hX
    simp only [vole.reconstruct_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hX.congr fun j hj _ _ => by simp [E.p_tau, show E.P.lo E.tau = _ from Params.lo_tau E.ok, hj]⟩
end columns

theorem correct_gates_spec {s : Nat → Bool} (hS : Is S 312 1 fun e _ => s e) (hN : Is N 312 10 g) (hX : Is X 312 10 v) :
    vole.reconstruct_loop1 ⟨0#usize, params.N_MULT⟩ X S N ⦃ r => Is r 312 10 fun e m => v e m ^^ (s e && g e m) ⦄ := by
  have hn : params.N_MULT.val = 312 := by simp [params.N_MULT]
  refine index_loop _ (fun k X => Is X 312 10 fun e m => v e m ^^ (e < k && (s e && g e m))) _ _ _ _ (by simp)
    (hX.congr fun _ _ _ _ => by simp) ?_ ?_
  · intro j it it' X hj e hX
    simp only [vole.reconstruct_loop1.body, e, bind_tc_ok]
    step with get_spec hS j 0#usize (by omega) (by simp) as ⟨b, hb⟩
    split
    · step with xor_row_spec hX hN j j le_rfl (by omega) (by omega) as ⟨Y, hY⟩
      exact ⟨_, rfl, hY.next_row (fun m hm => by simp [← hb, ‹b = true›, hm]) fun k m c => by simp [c]⟩
    · exact ⟨_, rfl, hX.next_row (fun m hm => by simp [← hb, ‹¬ b = true›]) fun _ _ _ => rfl⟩
  · intro it it' X e hX
    simp only [vole.reconstruct_loop1.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hX.congr fun j hj _ _ => by simp [hn, hj]⟩

/-- The verifier's columns from seeds that are right outside the hidden leaves. -/
theorem verifierCols_seeds {seeds : List K} {uh iv k} (hs : SeedsOf E seeds δ (E.C.leaves uh iv k)) (c) {j r : Nat}
    (hj : j < E.P.nD) (hr : r < E.P.lhat) :
    ((E.C.verifierCols δ c (E.C.streams iv (E.C.leaves uh iv k))).getD j 0).getLsbD r =
      ((parity (E.P.N (E.P.blk j)) fun t => t.testBit (j - E.P.lo (E.P.blk j)) && streamBit E seeds iv (E.P.blk j) t r) ^^
        shift E δ (fun i r => parity (E.P.N i) fun t => streamBit E seeds iv i t r) (fun i => (c.getD i 0).getLsbD) j r) := by
  let R := (List.range E.tau).map fun i => (List.range (E.P.N i)).map fun t => E.C.stream iv i (seeds.getD (E.first i + t) 0).val
  have ent {i t} (hi : i < E.tau) (ht : t < E.P.N i) : E.C.ent R i t = E.C.stream iv i (seeds.getD (E.first i + t) 0).val := by
    rw [Ctx.ent, range_map_getD _ _ hi, range_map_getD _ _ ht]
  have hb := Params.blk_lt E.ok hj
  have bit {t} (ht : t < E.P.N (E.P.blk j)) : (E.C.ent R (E.P.blk j) t).getLsbD r = streamBit E seeds iv (E.P.blk j) t r := by
    rw [ent hb ht, stream, getLsbD_prg, streamBit]; simp [hr]
  rw [verifierCols_congr δ c (R' := R) (by simp [R, streams]) fun i t hi ht hne => ?_,
    verifierCols_aff E.ok δ c (by simp [R]) j hj, sCols_getD _ hj, BitVec.getLsbD_xor, vOf, getLsbD_bvSum, shift]
  · refine congrArg₂ _ (parity_congr fun t ht => by rw [← bit ht]; split <;> simp [*]) ?_
    cases δ.getLsbD j
    · simp
    · rw [if_pos rfl, off, BitVec.getLsbD_xor, uOf, getLsbD_bvSum, cext, Bool.true_and]
      refine congrArg₂ _ (parity_congr fun t ht => bit ht) ?_
      split
      · simp [show E.P.blk j = 0 from ‹_›]
      · by_cases c : r < E.ell <;> simp [c, hr, Nat.pos_of_ne_zero ‹_›, BitVec.getLsbD_of_ge, Nat.le_of_not_lt]
  · have hi : i < E.tau := by simpa [streams] using hi
    rw [ent hi ht, hs.2 i hi t ht, if_neg hne, leaves_getD_getD _ _ _ hi ht, Ctx.ent, streams_leaves, range_map_getD _ _ hi,
      range_map_getD _ _ ht]

theorem vole_reconstruct_spec (t : tree.Tree) {ch : challenge.Chall3} {δ : E.C.Chal} (hc : ChalOf E ch δ) (uh) (k : _root_.Array E.C.Key)
    (b : Bytes 16#usize) (iv : BitVec 128) (h : Enc b.val iv) (hs : SeedsOf E t.seeds.val δ (E.C.leaves uh iv k))
    {M N : BitMatrix} {c cmult} (hM : Rows M c) (hN : Rows N cmult) :
    vole.reconstruct E.p t ch M N b ⦃ r =>
      let Y := E.C.verifierCols δ c (E.C.streams iv (E.C.leaves uh iv k))
      KeysOf E r (E.C.delta δ) (E.C.liftRows Y) (E.C.verifierMasks δ cmult Y (gateHashes E iv (E.C.labels Y))) ⦄ := by
  have hz := E.sizes
  have hl : E.ell ≤ E.P.lhat := Nat.le_add_right ..
  have hd : t.seeds.deref.val = t.seeds.val := by simp [alloc.vec.Vec.deref]
  simp only [vole.reconstruct, E.tables, challenge.Chall3.impl.bits, Std.lift, bind_tc_ok]
  step as ⟨x, hx⟩
  step with from_elements_spec as ⟨A, hA⟩
  step with n_delta_spec E as ⟨n, hn⟩
  step with slice_lanes_spec hA 0#usize n (by omega) as ⟨B, hB⟩
  step with transpose_spec hB as ⟨S, hS⟩
  replace hS : Is S E.P.nD 1 fun j _ => δ.getLsbD j := by
    rw [show n.val - 0 = E.P.nD from hn] at hS
    refine Is.congr hS fun j hj l hl => ?_
    simp [Nat.lt_one_iff.1 hl, Array.make, hx, hc.bits, show j < 128 by omega]
  step with convert_spec E t.seeds.deref (by simpa [hd] using hs.1) b iv h as ⟨U, X, hU, hX⟩
  step with shift_columns_spec E hS hU hM (by omega) hX as ⟨Z, hZ⟩
  generalize hY : E.C.verifierCols δ c (E.C.streams iv (E.C.leaves uh iv k)) = Y
  replace hZ : ColsOf E Z Y := ⟨hZ.rows, hZ.lanes, fun j hj r hr => by
    rw [hZ.entry j hj r (by omega), ← hY, verifierCols_seeds E hs c hj hr, hd]⟩
  step with gate_labels_spec E hZ as ⟨L, hL⟩
  step with gate_hashes_spec E b iv h _ (by simp [labels]) hL as ⟨H, hH⟩
  step with mix_rows_spec hS E.g as ⟨G, hG⟩
  step with transpose_spec hN as ⟨T, hT⟩
  step with correct_gates_spec hG hT hH as ⟨H', hH'⟩
  step with lift_spec E hZ (fun m => E.C.gateRow (gateHashes E iv (E.C.labels Y)) m ^^^ (E.C.gamma δ &&& cmult.getD m 0))
    (hH'.congr fun e he m _ => by simp [gateRow, gamma, dot_eq_parity, he]) as ⟨q, qbar, hq, hq'⟩
  step with mix_rows_spec hS E.w_crt as ⟨D, hD⟩
  step with transpose_spec hD as ⟨D', hD'⟩
  step with to_elements_spec hD' (by decide) as ⟨w, hw⟩
  have : 0 < w.length := by simp [hw]
  step as ⟨y, hy⟩
  refine ⟨?_, hq, hq'⟩
  simp only [hy, hw, getElem_tab]
  exact congrArg GF.mk (eq_bvOfFn fun i _ => (getLsbD_matVec ..).trans (parity_congr fun _ _ => Bool.and_comm ..)).symm

end FaestRefine
