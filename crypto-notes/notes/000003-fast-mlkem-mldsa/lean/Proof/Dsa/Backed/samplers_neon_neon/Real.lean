import Proof.Dsa.Backs
import Gen.Code.dsa_sample_neon
namespace PQ.Dsa
theorem samplers_neon_neon.eq : samplers "neon" = [("fastpq_dsa_sample_neon", .sample 1), ("fastpq_dsa_sample_neon", .sample 2), ("fastpq_dsa_sample_neon", .sample 3), ("fastpq_dsa_sample_neon", .sample 4), ("fastpq_dsa_sample_neon", .sample 5)] := by decide +kernel
theorem samplers_neon_neon.real0 : (Own.meaning (neon).target 160 (.sample 1)).sig.real Code.dsa_sample_neon = true := by decide +kernel
theorem samplers_neon_neon.real1 : (Own.meaning (neon).target 160 (.sample 2)).sig.real Code.dsa_sample_neon = true := by decide +kernel
theorem samplers_neon_neon.real2 : (Own.meaning (neon).target 160 (.sample 3)).sig.real Code.dsa_sample_neon = true := by decide +kernel
theorem samplers_neon_neon.real3 : (Own.meaning (neon).target 160 (.sample 4)).sig.real Code.dsa_sample_neon = true := by decide +kernel
theorem samplers_neon_neon.real4 : (Own.meaning (neon).target 160 (.sample 5)).sig.real Code.dsa_sample_neon = true := by decide +kernel
theorem samplers_neon_neon.real : ∀ e ∈ samplers "neon", (e.2.meaning (neon).target 160).sig.real Code.dsa_sample_neon = true :=
  samplers_neon_neon.eq ▸ List.forall_mem_cons.2 ⟨samplers_neon_neon.real0,
  List.forall_mem_cons.2 ⟨samplers_neon_neon.real1,
  List.forall_mem_cons.2 ⟨samplers_neon_neon.real2,
  List.forall_mem_cons.2 ⟨samplers_neon_neon.real3,
  List.forall_mem_cons.2 ⟨samplers_neon_neon.real4,
  List.forall_mem_nil _⟩⟩⟩⟩⟩
end PQ.Dsa
