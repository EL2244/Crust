import Proof.Dsa.Backed.etas_avx2_8.Real
import Proof.Sample.Acts
import Proof.Sample.Code.DsaAvx2Eta2
import Proof.Sample.Code.DsaAvx2Eta4
import Proof.Dsa.avx2.pack_eta2
import Proof.Dsa.avx2.pack_eta4
namespace PQ.Dsa
theorem etas_avx2_8 {asm} : Code.dsa_avx2 ∈ asm → Listed asm (x86 8).target 64 (etas "avx2") :=
  .of (etas_avx2_8.eq ▸ List.forall_mem_cons.2 ⟨Sample.dsa_eta2_avx2.samples.eta2_acts,
  List.forall_mem_cons.2 ⟨Sample.dsa_eta4_avx2.samples.eta4_acts,
  List.forall_mem_cons.2 ⟨(avx2.pack_eta2.means).acts,
  List.forall_mem_cons.2 ⟨(avx2.pack_eta4.means).acts,
  List.forall_mem_nil _⟩⟩⟩⟩) (List.all_eq_true.2 etas_avx2_8.real)
end PQ.Dsa
