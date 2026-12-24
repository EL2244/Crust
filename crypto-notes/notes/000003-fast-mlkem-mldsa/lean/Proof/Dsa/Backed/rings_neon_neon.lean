import Proof.Dsa.Backed.rings_neon_neon.Real
import Proof.Sample.Acts
import Proof.Dsa.neon.ntt_small
import Proof.Dsa.neon.prepare_t1
import Proof.Dsa.neon.mask_ntt17
import Proof.Dsa.neon.mask_ntt19
import Proof.Dsa.neon.z_ntt44
import Proof.Dsa.neon.key_row44
import Proof.Dsa.neon.commit_row44
import Proof.Dsa.neon.verify_row44_0
import Proof.Dsa.neon.verify_row44_1
import Proof.Dsa.neon.verify_row44_2
import Proof.Dsa.neon.verify_row44_3
import Proof.Dsa.neon.z_ntt65
import Proof.Dsa.neon.key_row65
import Proof.Dsa.neon.commit_row65
import Proof.Dsa.neon.verify_row65_0
import Proof.Dsa.neon.verify_row65_1
import Proof.Dsa.neon.verify_row65_2
import Proof.Dsa.neon.verify_row65_3
import Proof.Dsa.neon.verify_row65_4
import Proof.Dsa.neon.verify_row65_5
import Proof.Dsa.neon.z_ntt87
import Proof.Dsa.neon.key_row87
import Proof.Dsa.neon.commit_row87
import Proof.Dsa.neon.verify_row87_0
import Proof.Dsa.neon.verify_row87_1
import Proof.Dsa.neon.verify_row87_2
import Proof.Dsa.neon.verify_row87_3
import Proof.Dsa.neon.verify_row87_4
import Proof.Dsa.neon.verify_row87_5
import Proof.Dsa.neon.verify_row87_6
import Proof.Dsa.neon.verify_row87_7
namespace PQ.Dsa
theorem rings_neon_neon {asm} : Code.dsa_neon ∈ asm → Listed asm (neon).target 160 (rings "neon") :=
  .of (rings_neon_neon.eq ▸ List.forall_mem_cons.2 ⟨(neon.ntt_small.means).acts,
  List.forall_mem_cons.2 ⟨(neon.prepare_t1.means).acts,
  List.forall_mem_cons.2 ⟨(neon.mask_ntt17.means).acts,
  List.forall_mem_cons.2 ⟨(neon.mask_ntt19.means).acts,
  List.forall_mem_cons.2 ⟨(neon.z_ntt44.means).acts,
  List.forall_mem_cons.2 ⟨(neon.key_row44.means).acts,
  List.forall_mem_cons.2 ⟨(neon.commit_row44.means).acts,
  List.forall_mem_cons.2 ⟨(neon.verify_row44_0.means).acts,
  List.forall_mem_cons.2 ⟨(neon.verify_row44_1.means neon.verify_row44_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.verify_row44_2.means neon.verify_row44_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.verify_row44_3.means neon.verify_row44_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.z_ntt65.means).acts,
  List.forall_mem_cons.2 ⟨(neon.key_row65.means).acts,
  List.forall_mem_cons.2 ⟨(neon.commit_row65.means).acts,
  List.forall_mem_cons.2 ⟨(neon.verify_row65_0.means).acts,
  List.forall_mem_cons.2 ⟨(neon.verify_row65_1.means neon.verify_row65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.verify_row65_2.means neon.verify_row65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.verify_row65_3.means neon.verify_row65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.verify_row65_4.means neon.verify_row65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.verify_row65_5.means neon.verify_row65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.z_ntt87.means).acts,
  List.forall_mem_cons.2 ⟨(neon.key_row87.means).acts,
  List.forall_mem_cons.2 ⟨(neon.commit_row87.means).acts,
  List.forall_mem_cons.2 ⟨(neon.verify_row87_0.means).acts,
  List.forall_mem_cons.2 ⟨(neon.verify_row87_1.means neon.verify_row87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.verify_row87_2.means neon.verify_row87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.verify_row87_3.means neon.verify_row87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.verify_row87_4.means neon.verify_row87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.verify_row87_5.means neon.verify_row87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.verify_row87_6.means neon.verify_row87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.verify_row87_7.means neon.verify_row87_0.c0.met).acts,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) (List.all_eq_true.2 rings_neon_neon.real)
end PQ.Dsa
