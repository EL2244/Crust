import Proof.Dsa.Backed.samplers_avx512_16.Real
import Proof.Sample.Acts
import Proof.Sample.Code.DsaAvx512Sample
namespace PQ.Dsa
theorem samplers_avx512_16 {asm} : Code.dsa_avx512 ∈ asm → Listed asm (x86 16).target 64 (samplers "avx512") :=
  .of (samplers_avx512_16.eq ▸ List.forall_mem_cons.2 ⟨Sample.dsa_sample_avx512.samples.dsa_acts (by decide),
  List.forall_mem_cons.2 ⟨Sample.dsa_sample_avx512.samples.dsa_acts (by decide),
  List.forall_mem_cons.2 ⟨Sample.dsa_sample_avx512.samples.dsa_acts (by decide),
  List.forall_mem_cons.2 ⟨Sample.dsa_sample_avx512.samples.dsa_acts (by decide),
  List.forall_mem_cons.2 ⟨Sample.dsa_sample_avx512.samples.dsa_acts (by decide),
  List.forall_mem_nil _⟩⟩⟩⟩⟩) (List.all_eq_true.2 samplers_avx512_16.real)
end PQ.Dsa
