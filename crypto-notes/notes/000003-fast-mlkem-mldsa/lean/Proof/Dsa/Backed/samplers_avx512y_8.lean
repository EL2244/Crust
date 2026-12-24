import Proof.Dsa.Backed.samplers_avx512y_8.Real
import Proof.Sample.Acts
import Proof.Sample.Code.DsaAvx512ySample
namespace PQ.Dsa
theorem samplers_avx512y_8 {asm} : Code.dsa_avx512y ∈ asm → Listed asm (x86 8).target 64 (samplers "avx512y") :=
  .of (samplers_avx512y_8.eq ▸ List.forall_mem_cons.2 ⟨Sample.dsa_sample_avx512y.samples.dsa_acts (by decide),
  List.forall_mem_cons.2 ⟨Sample.dsa_sample_avx512y.samples.dsa_acts (by decide),
  List.forall_mem_cons.2 ⟨Sample.dsa_sample_avx512y.samples.dsa_acts (by decide),
  List.forall_mem_cons.2 ⟨Sample.dsa_sample_avx512y.samples.dsa_acts (by decide),
  List.forall_mem_cons.2 ⟨Sample.dsa_sample_avx512y.samples.dsa_acts (by decide),
  List.forall_mem_nil _⟩⟩⟩⟩⟩) (List.all_eq_true.2 samplers_avx512y_8.real)
end PQ.Dsa
