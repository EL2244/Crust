import Proof.Dsa.Backed.samplers_neon_neon.Real
import Proof.Sample.Acts
import Proof.Sample.Code.DsaNeonSample
namespace PQ.Dsa
theorem samplers_neon_neon {asm} : Code.dsa_sample_neon ∈ asm → Listed asm (neon).target 160 (samplers "neon") :=
  .of (samplers_neon_neon.eq ▸ List.forall_mem_cons.2 ⟨Sample.dsa_sample_neon.samples.dsa_acts (by decide),
  List.forall_mem_cons.2 ⟨Sample.dsa_sample_neon.samples.dsa_acts (by decide),
  List.forall_mem_cons.2 ⟨Sample.dsa_sample_neon.samples.dsa_acts (by decide),
  List.forall_mem_cons.2 ⟨Sample.dsa_sample_neon.samples.dsa_acts (by decide),
  List.forall_mem_cons.2 ⟨Sample.dsa_sample_neon.samples.dsa_acts (by decide),
  List.forall_mem_nil _⟩⟩⟩⟩⟩) (List.all_eq_true.2 samplers_neon_neon.real)
end PQ.Dsa
