import Proof.Bridge.Arm.Memory
import Proof.Bridge.Arm.Scalar
import Proof.Bridge.Arm.VectorSound

/-! # The working model follows the shared model at each word that both read -/

namespace FrodoAsm.Bridge.Arm

open Isa Isa.Core FrodoAsm.Arm

theorem pairs_sound : ∀ p ∈ pairs, p.sound := by
  simp only [pairs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact
    ⟨aese_sound, aesmc_sound, mlah_sound, sdot_sound, eorx_ror_sound, bicx_ror_sound, eor_sound,
      xar_sound, bcax_sound, bic_sound, sri64_sound, shl64_sound, rax1_sound, eor3_sound,
      ldrq_sound, ldrq_post_sound, ldpq_sound, ldpq_post_sound, trn1b_sound, trn2b_sound,
      trn1h_sound, trn2h_sound, uzp1b_sound, uzp2b_sound, and_sound, add16_sound, sub16_sound,
      trn1s_sound, trn2s_sound, trn1d_sound, trn2d_sound, ror_sound, addr_sound, addi_sound,
      subi_sound, subsi_sound, cmpr_sound, movx_sound, movz_sound, lsl_sound, ldpd_sound,
      ldrx_sound, ldrx_post_sound, ldpx_sound, strq_sound, stpq_sound, stpq_post_sound,
      stpd_sound, strx_sound, stpx_sound, uzp1h_sound, uzp1s_sound, uzp2s_sound, add64_sound,
      cmhi16_sound, shl32_sound, shl16_sound, duph_sound, dupxh_sound, dupxd_sound, insd0_sound,
      umov0_sound, insd1_sound, umov1_sound, movi0_sound, movib_sound, nop_sound⟩

theorem pick_sound {ps : List Pair} (hps : ∀ p ∈ ps, p.sound) {w : BitVec 32} {i : Instr}
    (h : pick ps w = some i) : ∃ n, Term.classify (ps.map (·.cls)) w = some n ∧ Sim n.rel i := by
  induction ps with
  | nil => cases h
  | cons p ps ih =>
    rw [List.map_cons, Term.classify]
    rw [pick] at h
    generalize Nat.beq _ _ = b at h ⊢
    cases b
    · exact ih (fun p hp => hps p (List.mem_cons_of_mem _ hp)) h
    · obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨n, hn, hps p List.mem_cons_self w n hn⟩

theorem shared_sound {w : BitVec 32} {i : Instr} (h : shared w = some i) :
    ∃ r, decode w = some r ∧ Sim r i := by
  unfold shared at h
  unfold decode
  split at h
  next c =>
    obtain ⟨e, h⟩ := Option.ite_none_left_eq_some.1 h
    cases h
    exact ⟨_, by rw [ite_eq_left c, ite_eq_right e], sim_bne w⟩
  next c =>
    rw [ite_eq_right c]
    split at h
    next c =>
      obtain ⟨e, h⟩ := Option.ite_none_left_eq_some.1 h
      cases h
      exact ⟨_, by rw [ite_eq_left c, ite_eq_right e], sim_cbz w⟩
    next c =>
      rw [ite_eq_right c]
      split at h
      next c => cases h; exact ⟨_, ite_eq_left c, sim_ret⟩
      next c =>
        obtain ⟨n, hn, g⟩ := pick_sound pairs_sound h
        exact ⟨_, (ite_eq_right c).trans (congrArg (Option.map Term.Ins.rel) hn), g⟩

end FrodoAsm.Bridge.Arm
