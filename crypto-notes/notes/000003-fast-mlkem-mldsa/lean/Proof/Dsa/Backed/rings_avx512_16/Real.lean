import Proof.Dsa.Backs
import Gen.Code.dsa_avx512
namespace PQ.Dsa
theorem rings_avx512_16.eq : rings "avx512" = [("fastpq_dsa_ntt_small_avx512", .nttSmall), ("fastpq_dsa_prepare_t1_avx512", .prepareT1), ("fastpq_dsa_mask_ntt17_avx512", .maskNtt 17), ("fastpq_dsa_mask_ntt19_avx512", .maskNtt 19), ("fastpq_dsa_z_ntt44_avx512", .zNtt 44), ("fastpq_dsa_key_row44_avx512", .keyRow 44), ("fastpq_dsa_commit_row44_avx512", .commitRow 44), ("fastpq_dsa_verify_row44_avx512", .verifyRow 44 0), ("fastpq_dsa_verify_row44_avx512", .verifyRow 44 1600), ("fastpq_dsa_verify_row44_avx512", .verifyRow 44 3200), ("fastpq_dsa_verify_row44_avx512", .verifyRow 44 4800), ("fastpq_dsa_z_ntt65_avx512", .zNtt 65), ("fastpq_dsa_key_row65_avx512", .keyRow 65), ("fastpq_dsa_commit_row65_avx512", .commitRow 65), ("fastpq_dsa_verify_row65_avx512", .verifyRow 65 0), ("fastpq_dsa_verify_row65_avx512", .verifyRow 65 1600), ("fastpq_dsa_verify_row65_avx512", .verifyRow 65 3200), ("fastpq_dsa_verify_row65_avx512", .verifyRow 65 4800), ("fastpq_dsa_verify_row65_avx512", .verifyRow 65 6400), ("fastpq_dsa_verify_row65_avx512", .verifyRow 65 8000), ("fastpq_dsa_z_ntt87_avx512", .zNtt 87), ("fastpq_dsa_key_row87_avx512", .keyRow 87), ("fastpq_dsa_commit_row87_avx512", .commitRow 87), ("fastpq_dsa_verify_row87_avx512", .verifyRow 87 0), ("fastpq_dsa_verify_row87_avx512", .verifyRow 87 1600), ("fastpq_dsa_verify_row87_avx512", .verifyRow 87 3200), ("fastpq_dsa_verify_row87_avx512", .verifyRow 87 4800), ("fastpq_dsa_verify_row87_avx512", .verifyRow 87 6400), ("fastpq_dsa_verify_row87_avx512", .verifyRow 87 8000), ("fastpq_dsa_verify_row87_avx512", .verifyRow 87 9600), ("fastpq_dsa_verify_row87_avx512", .verifyRow 87 11200)] := by decide +kernel
theorem rings_avx512_16.real0 : (Own.meaning (x86 16).target 64 (.nttSmall)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real1 : (Own.meaning (x86 16).target 64 (.prepareT1)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real2 : (Own.meaning (x86 16).target 64 (.maskNtt 17)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real3 : (Own.meaning (x86 16).target 64 (.maskNtt 19)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real4 : (Own.meaning (x86 16).target 64 (.zNtt 44)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real5 : (Own.meaning (x86 16).target 64 (.keyRow 44)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real6 : (Own.meaning (x86 16).target 64 (.commitRow 44)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real7 : (Own.meaning (x86 16).target 64 (.verifyRow 44 0)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real8 : (Own.meaning (x86 16).target 64 (.verifyRow 44 1600)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real9 : (Own.meaning (x86 16).target 64 (.verifyRow 44 3200)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real10 : (Own.meaning (x86 16).target 64 (.verifyRow 44 4800)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real11 : (Own.meaning (x86 16).target 64 (.zNtt 65)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real12 : (Own.meaning (x86 16).target 64 (.keyRow 65)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real13 : (Own.meaning (x86 16).target 64 (.commitRow 65)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real14 : (Own.meaning (x86 16).target 64 (.verifyRow 65 0)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real15 : (Own.meaning (x86 16).target 64 (.verifyRow 65 1600)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real16 : (Own.meaning (x86 16).target 64 (.verifyRow 65 3200)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real17 : (Own.meaning (x86 16).target 64 (.verifyRow 65 4800)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real18 : (Own.meaning (x86 16).target 64 (.verifyRow 65 6400)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real19 : (Own.meaning (x86 16).target 64 (.verifyRow 65 8000)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real20 : (Own.meaning (x86 16).target 64 (.zNtt 87)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real21 : (Own.meaning (x86 16).target 64 (.keyRow 87)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real22 : (Own.meaning (x86 16).target 64 (.commitRow 87)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real23 : (Own.meaning (x86 16).target 64 (.verifyRow 87 0)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real24 : (Own.meaning (x86 16).target 64 (.verifyRow 87 1600)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real25 : (Own.meaning (x86 16).target 64 (.verifyRow 87 3200)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real26 : (Own.meaning (x86 16).target 64 (.verifyRow 87 4800)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real27 : (Own.meaning (x86 16).target 64 (.verifyRow 87 6400)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real28 : (Own.meaning (x86 16).target 64 (.verifyRow 87 8000)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real29 : (Own.meaning (x86 16).target 64 (.verifyRow 87 9600)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real30 : (Own.meaning (x86 16).target 64 (.verifyRow 87 11200)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem rings_avx512_16.real : ∀ e ∈ rings "avx512", (e.2.meaning (x86 16).target 64).sig.real Code.dsa_avx512 = true :=
  rings_avx512_16.eq ▸ List.forall_mem_cons.2 ⟨rings_avx512_16.real0,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real1,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real2,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real3,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real4,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real5,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real6,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real7,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real8,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real9,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real10,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real11,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real12,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real13,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real14,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real15,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real16,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real17,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real18,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real19,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real20,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real21,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real22,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real23,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real24,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real25,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real26,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real27,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real28,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real29,
  List.forall_mem_cons.2 ⟨rings_avx512_16.real30,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end PQ.Dsa
