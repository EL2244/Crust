import Proof.Dsa.Backs
import Gen.Code.dsa_avx2
namespace PQ.Dsa
theorem challenges_avx2_8.eq : challenges "avx2" = [("fastpq_dsa_challenge_avx2", .challenge 136 39), ("fastpq_dsa_challenge_avx2", .challenge 136 49), ("fastpq_dsa_challenge_avx2", .challenge 136 60), ("fastpq_dsa_challenge_avx2", .challenge 272 39), ("fastpq_dsa_challenge_avx2", .challenge 272 49), ("fastpq_dsa_challenge_avx2", .challenge 272 60)] := by decide +kernel
theorem challenges_avx2_8.real0 : (Own.meaning (x86 8).target 64 (.challenge 136 39)).sig.real Code.dsa_avx2 = true := by decide +kernel
theorem challenges_avx2_8.real1 : (Own.meaning (x86 8).target 64 (.challenge 136 49)).sig.real Code.dsa_avx2 = true := by decide +kernel
theorem challenges_avx2_8.real2 : (Own.meaning (x86 8).target 64 (.challenge 136 60)).sig.real Code.dsa_avx2 = true := by decide +kernel
theorem challenges_avx2_8.real3 : (Own.meaning (x86 8).target 64 (.challenge 272 39)).sig.real Code.dsa_avx2 = true := by decide +kernel
theorem challenges_avx2_8.real4 : (Own.meaning (x86 8).target 64 (.challenge 272 49)).sig.real Code.dsa_avx2 = true := by decide +kernel
theorem challenges_avx2_8.real5 : (Own.meaning (x86 8).target 64 (.challenge 272 60)).sig.real Code.dsa_avx2 = true := by decide +kernel
theorem challenges_avx2_8.real : ∀ e ∈ challenges "avx2", (e.2.meaning (x86 8).target 64).sig.real Code.dsa_avx2 = true :=
  challenges_avx2_8.eq ▸ List.forall_mem_cons.2 ⟨challenges_avx2_8.real0,
  List.forall_mem_cons.2 ⟨challenges_avx2_8.real1,
  List.forall_mem_cons.2 ⟨challenges_avx2_8.real2,
  List.forall_mem_cons.2 ⟨challenges_avx2_8.real3,
  List.forall_mem_cons.2 ⟨challenges_avx2_8.real4,
  List.forall_mem_cons.2 ⟨challenges_avx2_8.real5,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
end PQ.Dsa
