import Proof.Dsa.Backed.etas_avx512_16.Real
import Proof.Sample.Acts
import Proof.Sample.Code.DsaAvx512Eta2
import Proof.Sample.Code.DsaAvx512Eta4
import Proof.Dsa.avx512.pack_eta2
import Proof.Dsa.avx512.pack_eta4
namespace PQ.Dsa
theorem etas_avx512_16 {asm} : Code.dsa_avx512 ∈ asm → Listed asm (x86 16).target 64 (etas "avx512") :=
  .of (etas_avx512_16.eq ▸ List.forall_mem_cons.2 ⟨Sample.dsa_eta2_avx512.samples.eta2_acts,
  List.forall_mem_cons.2 ⟨Sample.dsa_eta4_avx512.samples.eta4_acts,
  List.forall_mem_cons.2 ⟨(avx512.pack_eta2.means).acts,
  List.forall_mem_cons.2 ⟨(avx512.pack_eta4.means).acts,
  List.forall_mem_nil _⟩⟩⟩⟩) (List.all_eq_true.2 etas_avx512_16.real)
end PQ.Dsa
