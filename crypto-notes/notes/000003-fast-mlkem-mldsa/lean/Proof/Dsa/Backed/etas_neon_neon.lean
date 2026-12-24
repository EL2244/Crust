import Proof.Dsa.Backed.etas_neon_neon.Real
import Proof.Sample.Acts
import Proof.Sample.Code.DsaNeonEta2
import Proof.Sample.Code.DsaNeonEta4
import Proof.Dsa.neon.pack_eta2
import Proof.Dsa.neon.pack_eta4
namespace PQ.Dsa
theorem etas_neon_neon {asm} : Code.dsa_sample_neon ∈ asm → Listed asm (neon).target 160 (etas "neon") :=
  .of (etas_neon_neon.eq ▸ List.forall_mem_cons.2 ⟨Sample.dsa_eta2_neon.samples.eta2_acts,
  List.forall_mem_cons.2 ⟨Sample.dsa_eta4_neon.samples.eta4_acts,
  List.forall_mem_cons.2 ⟨(neon.pack_eta2.means).acts,
  List.forall_mem_cons.2 ⟨(neon.pack_eta4.means).acts,
  List.forall_mem_nil _⟩⟩⟩⟩) (List.all_eq_true.2 etas_neon_neon.real)
end PQ.Dsa
