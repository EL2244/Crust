import Proof.Dsa.Backs
import Gen.Code.dsa_wide
namespace PQ.Dsa
theorem rings_wide_neon.eq : rings "wide" = [("fastpq_dsa_ntt_small_wide", .nttSmall), ("fastpq_dsa_prepare_t1_wide", .prepareT1), ("fastpq_dsa_mask_ntt17_wide", .maskNtt 17), ("fastpq_dsa_mask_ntt19_wide", .maskNtt 19), ("fastpq_dsa_z_ntt44_wide", .zNtt 44), ("fastpq_dsa_key_row44_wide", .keyRow 44), ("fastpq_dsa_commit_row44_wide", .commitRow 44), ("fastpq_dsa_verify_row44_wide", .verifyRow 44 0), ("fastpq_dsa_verify_row44_wide", .verifyRow 44 1600), ("fastpq_dsa_verify_row44_wide", .verifyRow 44 3200), ("fastpq_dsa_verify_row44_wide", .verifyRow 44 4800), ("fastpq_dsa_z_ntt65_wide", .zNtt 65), ("fastpq_dsa_key_row65_wide", .keyRow 65), ("fastpq_dsa_commit_row65_wide", .commitRow 65), ("fastpq_dsa_verify_row65_wide", .verifyRow 65 0), ("fastpq_dsa_verify_row65_wide", .verifyRow 65 1600), ("fastpq_dsa_verify_row65_wide", .verifyRow 65 3200), ("fastpq_dsa_verify_row65_wide", .verifyRow 65 4800), ("fastpq_dsa_verify_row65_wide", .verifyRow 65 6400), ("fastpq_dsa_verify_row65_wide", .verifyRow 65 8000), ("fastpq_dsa_z_ntt87_wide", .zNtt 87), ("fastpq_dsa_key_row87_wide", .keyRow 87), ("fastpq_dsa_commit_row87_wide", .commitRow 87), ("fastpq_dsa_verify_row87_wide", .verifyRow 87 0), ("fastpq_dsa_verify_row87_wide", .verifyRow 87 1600), ("fastpq_dsa_verify_row87_wide", .verifyRow 87 3200), ("fastpq_dsa_verify_row87_wide", .verifyRow 87 4800), ("fastpq_dsa_verify_row87_wide", .verifyRow 87 6400), ("fastpq_dsa_verify_row87_wide", .verifyRow 87 8000), ("fastpq_dsa_verify_row87_wide", .verifyRow 87 9600), ("fastpq_dsa_verify_row87_wide", .verifyRow 87 11200)] := by decide +kernel
theorem rings_wide_neon.real0 : (Own.meaning (neon).target 160 (.nttSmall)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real1 : (Own.meaning (neon).target 160 (.prepareT1)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real2 : (Own.meaning (neon).target 160 (.maskNtt 17)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real3 : (Own.meaning (neon).target 160 (.maskNtt 19)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real4 : (Own.meaning (neon).target 160 (.zNtt 44)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real5 : (Own.meaning (neon).target 160 (.keyRow 44)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real6 : (Own.meaning (neon).target 160 (.commitRow 44)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real7 : (Own.meaning (neon).target 160 (.verifyRow 44 0)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real8 : (Own.meaning (neon).target 160 (.verifyRow 44 1600)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real9 : (Own.meaning (neon).target 160 (.verifyRow 44 3200)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real10 : (Own.meaning (neon).target 160 (.verifyRow 44 4800)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real11 : (Own.meaning (neon).target 160 (.zNtt 65)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real12 : (Own.meaning (neon).target 160 (.keyRow 65)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real13 : (Own.meaning (neon).target 160 (.commitRow 65)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real14 : (Own.meaning (neon).target 160 (.verifyRow 65 0)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real15 : (Own.meaning (neon).target 160 (.verifyRow 65 1600)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real16 : (Own.meaning (neon).target 160 (.verifyRow 65 3200)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real17 : (Own.meaning (neon).target 160 (.verifyRow 65 4800)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real18 : (Own.meaning (neon).target 160 (.verifyRow 65 6400)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real19 : (Own.meaning (neon).target 160 (.verifyRow 65 8000)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real20 : (Own.meaning (neon).target 160 (.zNtt 87)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real21 : (Own.meaning (neon).target 160 (.keyRow 87)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real22 : (Own.meaning (neon).target 160 (.commitRow 87)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real23 : (Own.meaning (neon).target 160 (.verifyRow 87 0)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real24 : (Own.meaning (neon).target 160 (.verifyRow 87 1600)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real25 : (Own.meaning (neon).target 160 (.verifyRow 87 3200)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real26 : (Own.meaning (neon).target 160 (.verifyRow 87 4800)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real27 : (Own.meaning (neon).target 160 (.verifyRow 87 6400)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real28 : (Own.meaning (neon).target 160 (.verifyRow 87 8000)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real29 : (Own.meaning (neon).target 160 (.verifyRow 87 9600)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real30 : (Own.meaning (neon).target 160 (.verifyRow 87 11200)).sig.real Code.dsa_wide = true := by decide +kernel
theorem rings_wide_neon.real : ∀ e ∈ rings "wide", (e.2.meaning (neon).target 160).sig.real Code.dsa_wide = true :=
  rings_wide_neon.eq ▸ List.forall_mem_cons.2 ⟨rings_wide_neon.real0,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real1,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real2,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real3,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real4,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real5,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real6,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real7,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real8,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real9,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real10,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real11,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real12,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real13,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real14,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real15,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real16,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real17,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real18,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real19,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real20,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real21,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real22,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real23,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real24,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real25,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real26,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real27,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real28,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real29,
  List.forall_mem_cons.2 ⟨rings_wide_neon.real30,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end PQ.Dsa
