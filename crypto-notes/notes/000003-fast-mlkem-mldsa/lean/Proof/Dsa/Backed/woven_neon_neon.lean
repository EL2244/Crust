import Proof.Dsa.Backed.woven_neon_neon.Real
import Proof.Sample.Acts
import Proof.Dsa.neon.mask_ntt17_with
import Proof.Dsa.neon.mask_ntt19_with
import Proof.Dsa.neon.commit_row44_with
import Proof.Dsa.neon.commit_row65_with
import Proof.Dsa.neon.commit_row87_with
namespace PQ.Dsa
theorem woven_neon_neon {asm} : Code.dsa_neon ∈ asm → Listed asm (neon).target 160 (woven "neon") :=
  .of (woven_neon_neon.eq ▸ List.forall_mem_cons.2 ⟨(neon.mask_ntt17_with.means).acts,
  List.forall_mem_cons.2 ⟨(neon.mask_ntt19_with.means).acts,
  List.forall_mem_cons.2 ⟨(neon.commit_row44_with.means).acts,
  List.forall_mem_cons.2 ⟨(neon.commit_row65_with.means).acts,
  List.forall_mem_cons.2 ⟨(neon.commit_row87_with.means).acts,
  List.forall_mem_nil _⟩⟩⟩⟩⟩) (List.all_eq_true.2 woven_neon_neon.real)
end PQ.Dsa
