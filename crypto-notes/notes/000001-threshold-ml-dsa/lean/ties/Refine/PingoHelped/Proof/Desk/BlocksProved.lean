import Refine.PingoHelped.Proof.Desk.BlocksBase
/-! # The requests of Answer -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open glaze_helped.coordinator (Coordinator Committed Session)
open List (range finRange ofFn)
namespace Bk
variable {Γ : Family} {K : Signer Γ} {co : Coordinator} {D : Desk}

theorem proof_length (hw : Words64) {d} (h : OnRow d Γ.row) (ℓ : engine.Layout) (hl : ℓ.attempts.val = K.size) (hs : K.size < 2 ^ 16) :
    names.proof_len d ℓ ⦃ r => r.val = K.proofLength ∧ r.val < 2 ^ 20 ⦄ := by
  obtain ⟨a, ea, ha⟩ := spec_imp_exists sizes_eq
  have ha' := tabled.1
  rw [ea, spec_ok] at ha'
  obtain ⟨w1, e⟩ := Nm.entry_widths h a ha'
  have w : widths a.val d.extra = Signer.entryWidths Γ := by rw [widths, ha, h.1.extra]; rfl
  refine spec_mono (proof_len_spec hw h ℓ (by omega)) fun r hr => ?_
  have top : Nat.clog 2 K.size ≤ 16 := (Nat.clog_le_iff_le_pow (by norm_num)).2 hs.le
  have s : (Signer.entryWidths Γ).sum ≤ 311 * 120 := by
    have := List.sum_le_card_nsmul _ 120 fun n hn => (w1 n hn).2
    rwa [w, show (Signer.entryWidths Γ).length = 311 by rw [Signer.entryWidths, List.length_map, sizes_length], smul_eq_mul] at this
  rw [← e, w, hl] at hr
  exact ⟨hr, by omega⟩

theorem with_proofs_spec (hw : Words64) (b : ℕ) (head : Slice U8) (act : Slice Usize) (ha : nats act.val = ofFn fun a => (K.seat b a).val)
    (p : Place Γ) (x : Usize) (hx : x.val = p) (m : Slice (alloc.vec.Vec U8)) (n : ℕ) (hm : Counted (owned m.val) Γ.row.active n) (hn : n < 2 ^ 20)
    (hh : head.length < 2 ^ 20) (small : Γ.row.active ≤ 17) : glaze_helped.coordinator.with_proofs head act x m ⦃ r =>
      bytes r.val = bytes head.val ++ ((finRange _).filter (K.seat b · ≠ p)).flatMap ((owned m.val)[·.val]!) ⦄ := by
  have mx := hw.max
  obtain ⟨la, ga⟩ := get_of_map ha
  have lm : m.val.length = Γ.row.active := by rw [← owned_length, hm.1]
  unfold glaze_helped.coordinator.with_proofs glaze_helped.coordinator.with_proofs_loop
  step as ⟨o, ho⟩
  refine index_loop _ (fun k (v : alloc.vec.Vec U8) => v.val.length ≤ head.length + k * n ∧
    bytes v.val = bytes head.val ++ (((finRange _).take k).filter (K.seat b · ≠ p)).flatMap ((owned m.val)[·.val]!)) _ _ _ _ (by simp) (by simp [ho]) ?_ ?_
  · intro i it it' v hi e ⟨h1, h2⟩
    have hi : i.val < Γ.row.active := by simpa [la] using hi
    have cut : (finRange Γ.row.active).take (i.val + 1) = (finRange _).take i.val ++ [⟨i.val, hi⟩] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hi)]; simp
    simp only [glaze_helped.coordinator.with_proofs_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    have eu : u.val = (K.seat b ⟨i.val, hi⟩).val := by rw [hu]; exact ga ⟨i.val, hi⟩ _
    rw [cut, List.filter_append, List.flatMap_append, Nat.succ_mul]
    split
    · rename_i k
      have k : K.seat b ⟨i.val, hi⟩ ≠ p := fun q => by rw [q, ← hx] at eu; scalar_tac
      step as ⟨w, hw'⟩
      have lw : w.val.length = n := by
        rw [← bytes_length, hw', ← owned_get _ _ (by omega)]
        exact hm.2 _ (by rw [getElem!_pos _ _ (by rw [owned_length]; omega)]; exact List.getElem_mem _)
      have : i.val * n ≤ 17 * 2 ^ 20 := Nat.mul_le_mul (by omega) hn.le
      step with extend_spec v (alloc.vec.Vec.deref w) (by rw [deref_val]; omega) as ⟨v1, hv1⟩
      refine ⟨_, rfl, by rw [hv1, deref_val, List.length_append]; omega, ?_⟩
      rw [hv1, bytes_append, h2, deref_val, hw', ← owned_get _ _ (by omega)]
      simp [k]
    · rename_i k
      have k : K.seat b ⟨i.val, hi⟩ = p := Fin.ext (by rw [← eu, ← hx]; scalar_tac)
      exact (spec_ok _).2 ⟨_, rfl, by omega, by simp [h2, k]⟩
  · intro it it' v e ⟨_, h2⟩
    simp only [glaze_helped.coordinator.with_proofs_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [la])] at h2⟩

theorem proved_did (hw : Words64) (h : IsDesk co K D) {s y} (hs : IsAsked K s y) (x : Slice (alloc.vec.Vec U8)) :
    Coordinator.proved co s x ⦃ Did AllSame (IsAsked K) (K.proved (owned x.val) D) y ⦄ := by
  have mx := hw.max
  have f := h.group.1.facts
  have row := h.group.1.row.1
  show Coordinator.proved co s x ⦃ r => Res AllSame r.1 (out (K.proved (owned x.val) D) y).1 ∧ IsAsked K r.2 (out (K.proved (owned x.val) D) y).2 ⦄
  unfold Coordinator.proved Signer.proved
  rw [out_bind, out_get]
  dsimp only
  step with owns_spec h hs.1 as ⟨r, hr⟩
  subst hr
  by_cases k : K.Owns D y.block
  swap
  · rw [must_neg k]
    simp only [k, if_false, branch_err, bind_tc_ok, residual_err, spec_ok]
    exact ⟨rfl, hs⟩
  rw [must_pos k]
  simp only [k, if_true, branch_ok, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
  step with proof_length hw row co.layout h.layout.2.1 h.layout.2.2.2.1 as ⟨n, hn, ln⟩
  step with lengths_spec as ⟨r, hr⟩
  rw [hn, row.1.active] at hr
  subst hr
  by_cases c : Counted (owned x.val) Γ.row.active K.proofLength
  swap
  · rw [must_neg c]
    simp only [c, if_false, branch_err, bind_tc_ok, residual_err, spec_ok]
    exact ⟨rfl, hs⟩
  rw [must_pos c, out_bind, out_orFail]
  simp only [c, if_true, branch_ok, bind_tc_ok]
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hs
  rcases e : s.call with _ | ⟨pick, call⟩ <;> rw [e] at s6 <;> rw [← s6]
  · exact (spec_ok _).2 ⟨rfl, s1, s2, s3, s4, s5, by rw [e]; exact s6, s7, s8⟩
  have lc : call.val.length < 2 ^ 16 := by simpa using (s8 (pick, bytes call.val) s6.symm).2
  simp only [Option.map_some, Option.elim_some, out_bind, out_set, out_pure, lift, bind_tc_ok]
  step with actives_spec h as ⟨act, ha⟩
  step as ⟨a, hnum⟩
  step as ⟨h0, hh0⟩
  step with extend_spec h0 (alloc.vec.Vec.deref call) (by simp [hh0]; omega) as ⟨h1, hh1⟩
  rw [s1.2.1] at ha hnum
  have eh : bytes h1.val = two y.block.b ++ bytes call.val := by rw [hh1, hh0, bytes_append, deref_val, to_slice_val, hnum]
  have lh : h1.val.length < 2 ^ 20 := by simp [hh1, hh0]; omega
  set z := ofFn fun p => two y.block.b ++ bytes call.val ++ ((finRange _).filter (K.seat y.block.b · ≠ p)).flatMap ((owned x.val)[·.val]!) with hz
  have lz : z.length = Γ.row.T := by simp [hz]
  have eT := row.1.T
  unfold Coordinator.proved_loop
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec (alloc.vec.Vec U8)) => owned v.val = z.take k) (fun v => owned v.val = z)
    _ _ _ (by simp) rfl ?_ ?_) fun v hv => ?_
  · intro i it it' v hi e hv
    have hi : i.val < Γ.row.T := by omega
    have vl : v.val.length = i.val := by simpa [owned, lz, hi.le] using congrArg List.length hv
    simp only [Coordinator.proved_loop.body, e, bind_tc_ok]
    step with with_proofs_spec hw y.block.b (alloc.vec.Vec.deref h1) (alloc.vec.Vec.deref act) (by rw [deref_val]; exact ha) ⟨i.val, hi⟩ i rfl x _ c
      (by omega) (by simpa using lh) (by omega) as ⟨t, ht⟩
    step as ⟨v1, hv1⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by omega), ← hv, hv1]
    simp only [owned, List.map_append, List.map_cons, List.map_nil, ht, deref_val, eh, hz, List.getElem_ofFn]
  · intro it it' v e hv
    simp only [Coordinator.proved_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by omega)] at hv⟩
  have lx : x.length = Γ.row.active := by rw [← c.1, owned_length]
  step with view_spec s.ct x (fun v hv => by have := c.2 _ (List.mem_map_of_mem hv); simp at this ⊢; omega) (alloc.vec.Vec.deref call)
    (by simp [Short]; omega) as ⟨vw, γ, h1, _⟩
  have ev : bytes vw.val = ofFn (folds Γ.row.active (.view (y.ct :: bytes call.val :: owned x.val))).1 := by
    rw [← Nm.ofFn_dig, h1, deref_val, s4, lx]
  exact ⟨hv, s1, s2, s3, s4, s5, rfl, ev, fun c hc => s8 c (s6.symm.trans hc)⟩

end Bk

end Refine.PingoHelped
