import Proof.Dsa.Backs
import Gen.Code.dsa_neon
namespace PQ.Dsa
theorem woven_neon_neon.eq : woven "neon" = [("fastpq_dsa_mask_ntt17_with_neon", .maskWith 17), ("fastpq_dsa_mask_ntt19_with_neon", .maskWith 19), ("fastpq_dsa_commit_row44_with_neon", .commitWith 44), ("fastpq_dsa_commit_row65_with_neon", .commitWith 65), ("fastpq_dsa_commit_row87_with_neon", .commitWith 87)] := by decide +kernel
theorem woven_neon_neon.real0 : (Own.meaning (neon).target 160 (.maskWith 17)).sig.real Code.dsa_neon = true := by decide +kernel
theorem woven_neon_neon.real1 : (Own.meaning (neon).target 160 (.maskWith 19)).sig.real Code.dsa_neon = true := by decide +kernel
theorem woven_neon_neon.real2 : (Own.meaning (neon).target 160 (.commitWith 44)).sig.real Code.dsa_neon = true := by decide +kernel
theorem woven_neon_neon.real3 : (Own.meaning (neon).target 160 (.commitWith 65)).sig.real Code.dsa_neon = true := by decide +kernel
theorem woven_neon_neon.real4 : (Own.meaning (neon).target 160 (.commitWith 87)).sig.real Code.dsa_neon = true := by decide +kernel
theorem woven_neon_neon.real : ∀ e ∈ woven "neon", (e.2.meaning (neon).target 160).sig.real Code.dsa_neon = true :=
  woven_neon_neon.eq ▸ List.forall_mem_cons.2 ⟨woven_neon_neon.real0,
  List.forall_mem_cons.2 ⟨woven_neon_neon.real1,
  List.forall_mem_cons.2 ⟨woven_neon_neon.real2,
  List.forall_mem_cons.2 ⟨woven_neon_neon.real3,
  List.forall_mem_cons.2 ⟨woven_neon_neon.real4,
  List.forall_mem_nil _⟩⟩⟩⟩⟩
end PQ.Dsa
