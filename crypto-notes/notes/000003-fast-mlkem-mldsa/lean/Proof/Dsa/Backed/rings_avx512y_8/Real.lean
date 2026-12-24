import Proof.Dsa.Backs
import Gen.Code.dsa_avx512y
namespace PQ.Dsa
theorem rings_avx512y_8.eq : rings "avx512y" = [("fastpq_dsa_ntt_small_avx512y", .nttSmall), ("fastpq_dsa_prepare_t1_avx512y", .prepareT1), ("fastpq_dsa_mask_ntt17_avx512y", .maskNtt 17), ("fastpq_dsa_mask_ntt19_avx512y", .maskNtt 19), ("fastpq_dsa_z_ntt44_avx512y", .zNtt 44), ("fastpq_dsa_key_row44_avx512y", .keyRow 44), ("fastpq_dsa_commit_row44_avx512y", .commitRow 44), ("fastpq_dsa_verify_row44_avx512y", .verifyRow 44 0), ("fastpq_dsa_verify_row44_avx512y", .verifyRow 44 1600), ("fastpq_dsa_verify_row44_avx512y", .verifyRow 44 3200), ("fastpq_dsa_verify_row44_avx512y", .verifyRow 44 4800), ("fastpq_dsa_z_ntt65_avx512y", .zNtt 65), ("fastpq_dsa_key_row65_avx512y", .keyRow 65), ("fastpq_dsa_commit_row65_avx512y", .commitRow 65), ("fastpq_dsa_verify_row65_avx512y", .verifyRow 65 0), ("fastpq_dsa_verify_row65_avx512y", .verifyRow 65 1600), ("fastpq_dsa_verify_row65_avx512y", .verifyRow 65 3200), ("fastpq_dsa_verify_row65_avx512y", .verifyRow 65 4800), ("fastpq_dsa_verify_row65_avx512y", .verifyRow 65 6400), ("fastpq_dsa_verify_row65_avx512y", .verifyRow 65 8000), ("fastpq_dsa_z_ntt87_avx512y", .zNtt 87), ("fastpq_dsa_key_row87_avx512y", .keyRow 87), ("fastpq_dsa_commit_row87_avx512y", .commitRow 87), ("fastpq_dsa_verify_row87_avx512y", .verifyRow 87 0), ("fastpq_dsa_verify_row87_avx512y", .verifyRow 87 1600), ("fastpq_dsa_verify_row87_avx512y", .verifyRow 87 3200), ("fastpq_dsa_verify_row87_avx512y", .verifyRow 87 4800), ("fastpq_dsa_verify_row87_avx512y", .verifyRow 87 6400), ("fastpq_dsa_verify_row87_avx512y", .verifyRow 87 8000), ("fastpq_dsa_verify_row87_avx512y", .verifyRow 87 9600), ("fastpq_dsa_verify_row87_avx512y", .verifyRow 87 11200)] := by decide +kernel
theorem rings_avx512y_8.real0 : (Own.meaning (x86 8).target 64 (.nttSmall)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real1 : (Own.meaning (x86 8).target 64 (.prepareT1)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real2 : (Own.meaning (x86 8).target 64 (.maskNtt 17)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real3 : (Own.meaning (x86 8).target 64 (.maskNtt 19)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real4 : (Own.meaning (x86 8).target 64 (.zNtt 44)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real5 : (Own.meaning (x86 8).target 64 (.keyRow 44)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real6 : (Own.meaning (x86 8).target 64 (.commitRow 44)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real7 : (Own.meaning (x86 8).target 64 (.verifyRow 44 0)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real8 : (Own.meaning (x86 8).target 64 (.verifyRow 44 1600)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real9 : (Own.meaning (x86 8).target 64 (.verifyRow 44 3200)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real10 : (Own.meaning (x86 8).target 64 (.verifyRow 44 4800)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real11 : (Own.meaning (x86 8).target 64 (.zNtt 65)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real12 : (Own.meaning (x86 8).target 64 (.keyRow 65)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real13 : (Own.meaning (x86 8).target 64 (.commitRow 65)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real14 : (Own.meaning (x86 8).target 64 (.verifyRow 65 0)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real15 : (Own.meaning (x86 8).target 64 (.verifyRow 65 1600)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real16 : (Own.meaning (x86 8).target 64 (.verifyRow 65 3200)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real17 : (Own.meaning (x86 8).target 64 (.verifyRow 65 4800)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real18 : (Own.meaning (x86 8).target 64 (.verifyRow 65 6400)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real19 : (Own.meaning (x86 8).target 64 (.verifyRow 65 8000)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real20 : (Own.meaning (x86 8).target 64 (.zNtt 87)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real21 : (Own.meaning (x86 8).target 64 (.keyRow 87)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real22 : (Own.meaning (x86 8).target 64 (.commitRow 87)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real23 : (Own.meaning (x86 8).target 64 (.verifyRow 87 0)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real24 : (Own.meaning (x86 8).target 64 (.verifyRow 87 1600)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real25 : (Own.meaning (x86 8).target 64 (.verifyRow 87 3200)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real26 : (Own.meaning (x86 8).target 64 (.verifyRow 87 4800)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real27 : (Own.meaning (x86 8).target 64 (.verifyRow 87 6400)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real28 : (Own.meaning (x86 8).target 64 (.verifyRow 87 8000)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real29 : (Own.meaning (x86 8).target 64 (.verifyRow 87 9600)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real30 : (Own.meaning (x86 8).target 64 (.verifyRow 87 11200)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem rings_avx512y_8.real : ∀ e ∈ rings "avx512y", (e.2.meaning (x86 8).target 64).sig.real Code.dsa_avx512y = true :=
  rings_avx512y_8.eq ▸ List.forall_mem_cons.2 ⟨rings_avx512y_8.real0,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real1,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real2,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real3,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real4,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real5,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real6,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real7,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real8,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real9,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real10,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real11,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real12,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real13,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real14,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real15,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real16,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real17,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real18,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real19,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real20,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real21,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real22,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real23,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real24,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real25,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real26,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real27,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real28,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real29,
  List.forall_mem_cons.2 ⟨rings_avx512y_8.real30,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end PQ.Dsa
