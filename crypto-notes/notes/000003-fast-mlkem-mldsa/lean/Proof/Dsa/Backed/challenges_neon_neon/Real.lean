import Proof.Dsa.Backs
import Gen.Code.dsa_sample_neon
namespace PQ.Dsa
theorem challenges_neon_neon.eq : challenges "neon" = [("fastpq_dsa_challenge_neon", .challenge 136 39), ("fastpq_dsa_challenge_neon", .challenge 136 49), ("fastpq_dsa_challenge_neon", .challenge 136 60), ("fastpq_dsa_challenge_neon", .challenge 272 39), ("fastpq_dsa_challenge_neon", .challenge 272 49), ("fastpq_dsa_challenge_neon", .challenge 272 60)] := by decide +kernel
theorem challenges_neon_neon.real0 : (Own.meaning (neon).target 160 (.challenge 136 39)).sig.real Code.dsa_sample_neon = true := by decide +kernel
theorem challenges_neon_neon.real1 : (Own.meaning (neon).target 160 (.challenge 136 49)).sig.real Code.dsa_sample_neon = true := by decide +kernel
theorem challenges_neon_neon.real2 : (Own.meaning (neon).target 160 (.challenge 136 60)).sig.real Code.dsa_sample_neon = true := by decide +kernel
theorem challenges_neon_neon.real3 : (Own.meaning (neon).target 160 (.challenge 272 39)).sig.real Code.dsa_sample_neon = true := by decide +kernel
theorem challenges_neon_neon.real4 : (Own.meaning (neon).target 160 (.challenge 272 49)).sig.real Code.dsa_sample_neon = true := by decide +kernel
theorem challenges_neon_neon.real5 : (Own.meaning (neon).target 160 (.challenge 272 60)).sig.real Code.dsa_sample_neon = true := by decide +kernel
theorem challenges_neon_neon.real : ∀ e ∈ challenges "neon", (e.2.meaning (neon).target 160).sig.real Code.dsa_sample_neon = true :=
  challenges_neon_neon.eq ▸ List.forall_mem_cons.2 ⟨challenges_neon_neon.real0,
  List.forall_mem_cons.2 ⟨challenges_neon_neon.real1,
  List.forall_mem_cons.2 ⟨challenges_neon_neon.real2,
  List.forall_mem_cons.2 ⟨challenges_neon_neon.real3,
  List.forall_mem_cons.2 ⟨challenges_neon_neon.real4,
  List.forall_mem_cons.2 ⟨challenges_neon_neon.real5,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
end PQ.Dsa
