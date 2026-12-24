import Proof.Dsa.Backs
import Gen.Code.dsa_avx512
namespace PQ.Dsa
theorem samplers_avx512_16.eq : samplers "avx512" = [("fastpq_dsa_sample_avx512", .sample 1), ("fastpq_dsa_sample_avx512", .sample 2), ("fastpq_dsa_sample_avx512", .sample 3), ("fastpq_dsa_sample_avx512", .sample 4), ("fastpq_dsa_sample_avx512", .sample 5)] := by decide +kernel
theorem samplers_avx512_16.real0 : (Own.meaning (x86 16).target 64 (.sample 1)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem samplers_avx512_16.real1 : (Own.meaning (x86 16).target 64 (.sample 2)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem samplers_avx512_16.real2 : (Own.meaning (x86 16).target 64 (.sample 3)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem samplers_avx512_16.real3 : (Own.meaning (x86 16).target 64 (.sample 4)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem samplers_avx512_16.real4 : (Own.meaning (x86 16).target 64 (.sample 5)).sig.real Code.dsa_avx512 = true := by decide +kernel
theorem samplers_avx512_16.real : ∀ e ∈ samplers "avx512", (e.2.meaning (x86 16).target 64).sig.real Code.dsa_avx512 = true :=
  samplers_avx512_16.eq ▸ List.forall_mem_cons.2 ⟨samplers_avx512_16.real0,
  List.forall_mem_cons.2 ⟨samplers_avx512_16.real1,
  List.forall_mem_cons.2 ⟨samplers_avx512_16.real2,
  List.forall_mem_cons.2 ⟨samplers_avx512_16.real3,
  List.forall_mem_cons.2 ⟨samplers_avx512_16.real4,
  List.forall_mem_nil _⟩⟩⟩⟩⟩
end PQ.Dsa
