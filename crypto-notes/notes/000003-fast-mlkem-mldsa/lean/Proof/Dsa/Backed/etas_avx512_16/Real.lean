import Proof.Dsa.Backs
import Gen.Code.dsa_avx512
namespace PQ.Dsa
theorem etas_avx512_16.eq : etas "avx512" = [("fastpq_dsa_eta2_avx512", .eta 2), ("fastpq_dsa_eta4_avx512", .eta 4), ("fastpq_dsa_pack_eta2_avx512", .packEta 2), ("fastpq_dsa_pack_eta4_avx512", .packEta 4)] := by decide +kernel
theorem etas_avx512_16.real0 : (Own.meaning (x86 16).target 64 (.eta 2)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem etas_avx512_16.real1 : (Own.meaning (x86 16).target 64 (.eta 4)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem etas_avx512_16.real2 : (Own.meaning (x86 16).target 64 (.packEta 2)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem etas_avx512_16.real3 : (Own.meaning (x86 16).target 64 (.packEta 4)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem etas_avx512_16.real : ∀ e ∈ etas "avx512", (e.2.meaning (x86 16).target 64).sig.real Code.dsa_avx512 = true :=
  etas_avx512_16.eq ▸ List.forall_mem_cons.2 ⟨etas_avx512_16.real0,
  List.forall_mem_cons.2 ⟨etas_avx512_16.real1,
  List.forall_mem_cons.2 ⟨etas_avx512_16.real2,
  List.forall_mem_cons.2 ⟨etas_avx512_16.real3,
  List.forall_mem_nil _⟩⟩⟩⟩
end PQ.Dsa
