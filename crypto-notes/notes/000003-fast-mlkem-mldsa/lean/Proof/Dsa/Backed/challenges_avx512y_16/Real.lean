import Proof.Dsa.Backs
import Gen.Code.dsa_avx512y
namespace PQ.Dsa
theorem challenges_avx512y_16.eq : challenges "avx512y" = [("fastpq_dsa_challenge_avx512y", .challenge 136 39), ("fastpq_dsa_challenge_avx512y", .challenge 136 49), ("fastpq_dsa_challenge_avx512y", .challenge 136 60), ("fastpq_dsa_challenge_avx512y", .challenge 272 39), ("fastpq_dsa_challenge_avx512y", .challenge 272 49), ("fastpq_dsa_challenge_avx512y", .challenge 272 60)] := by decide +kernel
theorem challenges_avx512y_16.real0 : (Own.meaning (x86 16).target 64 (.challenge 136 39)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem challenges_avx512y_16.real1 : (Own.meaning (x86 16).target 64 (.challenge 136 49)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem challenges_avx512y_16.real2 : (Own.meaning (x86 16).target 64 (.challenge 136 60)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem challenges_avx512y_16.real3 : (Own.meaning (x86 16).target 64 (.challenge 272 39)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem challenges_avx512y_16.real4 : (Own.meaning (x86 16).target 64 (.challenge 272 49)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem challenges_avx512y_16.real5 : (Own.meaning (x86 16).target 64 (.challenge 272 60)).sig.real Code.dsa_avx512y = true := by decide +kernel
theorem challenges_avx512y_16.real : ∀ e ∈ challenges "avx512y", (e.2.meaning (x86 16).target 64).sig.real Code.dsa_avx512y = true :=
  challenges_avx512y_16.eq ▸ List.forall_mem_cons.2 ⟨challenges_avx512y_16.real0,
  List.forall_mem_cons.2 ⟨challenges_avx512y_16.real1,
  List.forall_mem_cons.2 ⟨challenges_avx512y_16.real2,
  List.forall_mem_cons.2 ⟨challenges_avx512y_16.real3,
  List.forall_mem_cons.2 ⟨challenges_avx512y_16.real4,
  List.forall_mem_cons.2 ⟨challenges_avx512y_16.real5,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
end PQ.Dsa
