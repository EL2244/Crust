import Proof.Dsa.Backs
import Gen.Code.dsa_sample_neon
namespace PQ.Dsa
theorem etas_neon_neon.eq : etas "neon" = [("fastpq_dsa_eta2_neon", .eta 2), ("fastpq_dsa_eta4_neon", .eta 4), ("fastpq_dsa_pack_eta2_neon", .packEta 2), ("fastpq_dsa_pack_eta4_neon", .packEta 4)] := by decide +kernel
theorem etas_neon_neon.real0 : (Own.meaning (neon).target 160 (.eta 2)).sig.real Code.dsa_sample_neon = true := by decide +kernel
theorem etas_neon_neon.real1 : (Own.meaning (neon).target 160 (.eta 4)).sig.real Code.dsa_sample_neon = true := by decide +kernel
theorem etas_neon_neon.real2 : (Own.meaning (neon).target 160 (.packEta 2)).sig.real Code.dsa_sample_neon = true := by decide +kernel
theorem etas_neon_neon.real3 : (Own.meaning (neon).target 160 (.packEta 4)).sig.real Code.dsa_sample_neon = true := by decide +kernel
theorem etas_neon_neon.real : ∀ e ∈ etas "neon", (e.2.meaning (neon).target 160).sig.real Code.dsa_sample_neon = true :=
  etas_neon_neon.eq ▸ List.forall_mem_cons.2 ⟨etas_neon_neon.real0,
  List.forall_mem_cons.2 ⟨etas_neon_neon.real1,
  List.forall_mem_cons.2 ⟨etas_neon_neon.real2,
  List.forall_mem_cons.2 ⟨etas_neon_neon.real3,
  List.forall_mem_nil _⟩⟩⟩⟩
end PQ.Dsa
