import Proof.Dsa.Backed.samplers_avx2_8.Real
import Proof.Sample.Acts
import Proof.Sample.Code.DsaAvx2Sample
namespace PQ.Dsa
theorem samplers_avx2_8 {asm} : Code.dsa_avx2 ∈ asm → Listed asm (x86 8).target 64 (samplers "avx2") :=
  .of (samplers_avx2_8.eq ▸ List.forall_mem_cons.2 ⟨Sample.dsa_sample_avx2.samples.dsa_acts (by decide),
  List.forall_mem_cons.2 ⟨Sample.dsa_sample_avx2.samples.dsa_acts (by decide),
  List.forall_mem_cons.2 ⟨Sample.dsa_sample_avx2.samples.dsa_acts (by decide),
  List.forall_mem_cons.2 ⟨Sample.dsa_sample_avx2.samples.dsa_acts (by decide),
  List.forall_mem_cons.2 ⟨Sample.dsa_sample_avx2.samples.dsa_acts (by decide),
  List.forall_mem_nil _⟩⟩⟩⟩⟩) (List.all_eq_true.2 samplers_avx2_8.real)
end PQ.Dsa
