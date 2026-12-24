import FaestRefine.Proof.Basic
import Faest.Proof.BitsLin
/-! tables.rs: the constants are those of `Faest/Spec/Tables`. -/
namespace FaestRefine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits

theorem table_rows_spec (s : Slice U128) {l : List Nat} (h : s.val.map (·.val) = l) :
    tables.rows s ⦃ M => Is M l.length 128 fun r c => (l.getD r 0).testBit c ⦄ := by
  subst h
  have : tables.rows_loop ⟨0#usize, s.len⟩ s (alloc.vec.Vec.with_capacity K s.len) ⦃ r => r.val = s.val.map (⟨·.bv⟩) ⦄ := by
    refine index_loop _ (fun k (r : alloc.vec.Vec K) => r.val = (s.val.take k).map (⟨·.bv⟩)) _ _ _ _ (by simp)
      (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
    · intro i it it' r hi e hr
      have hi' : i.val < s.val.length := by simpa using hi
      have hl : r.val.length = i.val := by simp [hr]; omega
      simp only [tables.rows_loop.body, e, bind_tc_ok, List.take_succ_eq_append_getElem hi', List.map_append]
      step*
      simp [*, -List.map_take]
    · intro it it' r e hr
      simp [tables.rows_loop.body, e, hr]
  unfold tables.rows
  step with this as ⟨v, hv⟩
  refine spec_mono (from_elements_spec _) fun M hM => ?_
  simp only [Slice.length, alloc.vec.Vec.deref, Slice.from_val, hv, List.length_map] at hM ⊢
  refine hM.congr fun r hr c _ => ?_
  rw [List.getD_eq_getElem _ _ (by simpa), List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_map]
  rfl

/-- What the proofs use of the tables. -/
structure TablesOf (t : tables.Tables) (raw : RawTables) (nD tau : Nat) : Prop where
  moduli : t.moduli.val.map (·.val) = tab tau (raw.Mi.getD · 0)
  w_crt : Lanes t.w_crt (Vector.ofFn fun i : Fin nD => BitVec.ofNat 128 (raw.Wcrt.getD i 0))
  w_tree : Lanes t.w_tree (Vector.ofFn fun i : Fin nD => BitVec.ofNat 128 (raw.Wtree.getD i 0))
  w_gate : Lanes t.w_gate (Vector.ofFn fun i : Fin 312 => BitVec.ofNat 128 (raw.Wgate.getD i 0))
  g : Rows t.g (Vector.ofFn fun i : Fin 312 => BitVec.ofNat nD (raw.G.getD i 0))
  w_mask : Is t.w_mask 128 128 fun r l => (if l < nD then
    (Vector.ofFn fun i : Fin nD => BitVec.ofNat 128 (raw.Wcrt.getD i 0)).getD l 0 else .ofNat 128 (raw.Mtree <<< (l - nD))).getLsbD r
  f : Rows t.f (Vector.ofFn fun i : Fin 312 => BitVec.ofNat 128 (raw.F.getD i 0))

theorem build_spec (raw : RawTables) {nD tau : Nat} {m : Slice U16} {a b c f g : Slice U128} (hn : nD ≤ 128)
    (hm : m.val.map (·.val) = tab tau (raw.Mi.getD · 0))
    (ha : a.val.map (·.val) = raw.Wcrt ++ tab (128 - nD) (raw.Mtree <<< ·)) (hb : b.val.map (·.val) = raw.Wtree)
    (hc : c.val.map (·.val) = raw.Wgate) (hf : f.val.map (·.val) = raw.F) (hg : g.val.map (·.val) = raw.G)
    (hl : raw.Wcrt.length = nD ∧ raw.Wtree.length = nD ∧ raw.Wgate.length = 312 ∧ raw.F.length = 312 ∧ raw.G.length = 312) :
    tables.build m a b c f g ⦃ t => TablesOf t raw nD tau ⦄ := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := hl
  have lb : b.len.val = nD := by simpa [l2] using congrArg List.length hb
  unfold tables.build
  step with table_rows_spec a ha as ⟨A, hA⟩
  step with transpose_spec hA as ⟨A', hA'⟩
  rw [show (raw.Wcrt ++ tab (128 - nD) (raw.Mtree <<< ·)).length = 128 by simp [tab, l1]; omega] at hA'
  step as ⟨v, hv⟩
  step with slice_lanes_spec hA' 0#usize b.len (lb ▸ hn) as ⟨C, hC⟩
  step with table_rows_spec b hb as ⟨B, hB⟩
  step with transpose_spec hB as ⟨B', hB'⟩
  step with table_rows_spec c hc as ⟨D, hD⟩
  step with transpose_spec hD as ⟨D', hD'⟩
  step with table_rows_spec f hf as ⟨F, hF⟩
  step with table_rows_spec g hg as ⟨G, hG⟩
  step with slice_lanes_spec hG 0#usize b.len (lb ▸ hn) as ⟨G', hG'⟩
  simp only [lb, l2, l3, l4, l5, show (0#usize).val = 0 from rfl, Nat.sub_zero, Nat.zero_add] at hC hB' hD' hF hG'
  refine ⟨by rw [← hm, hv]; rfl, hC.congr ?_, hB'.congr ?_, hD'.congr ?_, hG'.congr ?_, hA'.congr ?_, hF.congr ?_⟩ <;>
    intro r hr c hc
  · simp only [getD_ofFn _ _ hc, BitVec.getLsbD_ofNat, hr, decide_true, Bool.true_and, List.getD_append _ _ _ _ (l1 ▸ hc)]
  · simp only [getD_ofFn _ _ hc, BitVec.getLsbD_ofNat, hr, decide_true, Bool.true_and]
  · simp only [getD_ofFn _ _ hc, BitVec.getLsbD_ofNat, hr, decide_true, Bool.true_and]
  · simp only [getD_ofFn _ _ hr, BitVec.getLsbD_ofNat, hc, decide_true, Bool.true_and]
  · by_cases h : c < nD
    · simp only [h, if_true, getD_ofFn _ _ h, BitVec.getLsbD_ofNat, hr, decide_true, Bool.true_and]
      rw [List.getD_append _ _ _ _ (l1 ▸ h)]
    · simp only [h, if_false, BitVec.getLsbD_ofNat, hr, decide_true, Bool.true_and]
      rw [List.getD_append_right _ _ _ _ (by omega), l1]
      simp [tab, List.getD_eq_getElem?_getD, show c - nD < 128 - nD by omega]
  · simp only [getD_ofFn _ _ hr, BitVec.getLsbD_ofNat, hc, decide_true, Bool.true_and]

theorem fast_spec {p : params.Params} (h : p.tau.val = 17) : p.tables ⦃ t => TablesOf t t128_17_8 120 17 ⦄ := by
  have : p.tau = params.EM_128F.tau := by simp [params.EM_128F]; scalar_tac
  simp only [params.Params.tables, tables.of, if_pos this, tables.of.FAST, std.sync.once_lock.OnceLock.new,
    std.sync.once_lock.OnceLock.get_or_init, tables.of.closure.Insts.CoreOpsFunctionFnOnceTupleTables.call_once, lift, bind_tc_ok]
  refine build_spec _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem small_spec {p : params.Params} (h : p.tau.val = 11) : p.tables ⦃ t => TablesOf t t128_11_7 121 11 ⦄ := by
  have : p.tau ≠ params.EM_128F.tau := by simp [params.EM_128F]; scalar_tac
  simp only [params.Params.tables, tables.of, if_neg this, tables.of.SMALL, std.sync.once_lock.OnceLock.new,
    std.sync.once_lock.OnceLock.get_or_init, tables.of.closure_1.Insts.CoreOpsFunctionFnOnceTupleTables.call_once, lift, bind_tc_ok]
  refine build_spec _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

end FaestRefine
