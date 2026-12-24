import Proof.Api.Exposes
import Proof.Api.Hashing
import Proof.Api.PreparedKem
import Proof.Api.PreparedDsa
/-! # Sequences of calls on both architectures -/
namespace PQ.Api

theorem prepared : ∀ A ∈ [x86 Text.apiX86, a64 Text.apiA64], ∀ B cpu, cpu < 2 ^ 32 →
    (∀ K, Offers A B cpu (MlKem.api K) → MlKem.Prepared A B cpu) ∧ ∀ K, Offers A B cpu (MlDsa.api K) → MlDsa.Prepared A B cpu := fun A h B cpu c =>
  have tag : ∀ cpu, Selects A cpu := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact x86_tag _
    · exact a64_tag _
  ⟨kem_prepared tag (api A h).1 B cpu c, dsa_prepared tag (api A h).2.1 B cpu c⟩

end PQ.Api
