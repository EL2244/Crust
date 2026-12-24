import Proof.Dsa.Backs
import Gen.Code.dsa_avx2
namespace PQ.Dsa
theorem etas_avx2_8.eq : etas "avx2" = [("fastpq_dsa_eta2_avx2", .eta 2), ("fastpq_dsa_eta4_avx2", .eta 4), ("fastpq_dsa_pack_eta2_avx2", .packEta 2), ("fastpq_dsa_pack_eta4_avx2", .packEta 4)] := by decide +kernel
theorem etas_avx2_8.real0 : (Own.meaning (x86 8).target 64 (.eta 2)).sig.real Code.dsa_avx2 = true := by decide +kernel
theorem etas_avx2_8.real1 : (Own.meaning (x86 8).target 64 (.eta 4)).sig.real Code.dsa_avx2 = true := by decide +kernel
theorem etas_avx2_8.real2 : (Own.meaning (x86 8).target 64 (.packEta 2)).sig.real Code.dsa_avx2 = true := by decide +kernel
theorem etas_avx2_8.real3 : (Own.meaning (x86 8).target 64 (.packEta 4)).sig.real Code.dsa_avx2 = true := by decide +kernel
theorem etas_avx2_8.real : ∀ e ∈ etas "avx2", (e.2.meaning (x86 8).target 64).sig.real Code.dsa_avx2 = true :=
  etas_avx2_8.eq ▸ List.forall_mem_cons.2 ⟨etas_avx2_8.real0,
  List.forall_mem_cons.2 ⟨etas_avx2_8.real1,
  List.forall_mem_cons.2 ⟨etas_avx2_8.real2,
  List.forall_mem_cons.2 ⟨etas_avx2_8.real3,
  List.forall_mem_nil _⟩⟩⟩⟩
end PQ.Dsa
