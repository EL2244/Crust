import Proof.Dsa.Backed.rings_avx512y_8.Real
import Proof.Sample.Acts
import Proof.Dsa.avx512y.ntt_small
import Proof.Dsa.avx512y.prepare_t1
import Proof.Dsa.avx512y.mask_ntt17
import Proof.Dsa.avx512y.mask_ntt19
import Proof.Dsa.avx512y.z_ntt44
import Proof.Dsa.avx512y.key_row44
import Proof.Dsa.avx512y.commit_row44
import Proof.Dsa.avx512y.verify_row44_0
import Proof.Dsa.avx512y.verify_row44_1
import Proof.Dsa.avx512y.verify_row44_2
import Proof.Dsa.avx512y.verify_row44_3
import Proof.Dsa.avx512y.z_ntt65
import Proof.Dsa.avx512y.key_row65
import Proof.Dsa.avx512y.commit_row65
import Proof.Dsa.avx512y.verify_row65_0
import Proof.Dsa.avx512y.verify_row65_1
import Proof.Dsa.avx512y.verify_row65_2
import Proof.Dsa.avx512y.verify_row65_3
import Proof.Dsa.avx512y.verify_row65_4
import Proof.Dsa.avx512y.verify_row65_5
import Proof.Dsa.avx512y.z_ntt87
import Proof.Dsa.avx512y.key_row87
import Proof.Dsa.avx512y.commit_row87
import Proof.Dsa.avx512y.verify_row87_0
import Proof.Dsa.avx512y.verify_row87_1
import Proof.Dsa.avx512y.verify_row87_2
import Proof.Dsa.avx512y.verify_row87_3
import Proof.Dsa.avx512y.verify_row87_4
import Proof.Dsa.avx512y.verify_row87_5
import Proof.Dsa.avx512y.verify_row87_6
import Proof.Dsa.avx512y.verify_row87_7
namespace PQ.Dsa
theorem rings_avx512y_8 {asm} : Code.dsa_avx512y ∈ asm → Listed asm (x86 8).target 64 (rings "avx512y") :=
  .of (rings_avx512y_8.eq ▸ List.forall_mem_cons.2 ⟨(avx512y.ntt_small.means).acts,
  List.forall_mem_cons.2 ⟨(avx512y.prepare_t1.means).acts,
  List.forall_mem_cons.2 ⟨(avx512y.mask_ntt17.means).acts,
  List.forall_mem_cons.2 ⟨(avx512y.mask_ntt19.means).acts,
  List.forall_mem_cons.2 ⟨(avx512y.z_ntt44.means).acts,
  List.forall_mem_cons.2 ⟨(avx512y.key_row44.means).acts,
  List.forall_mem_cons.2 ⟨(avx512y.commit_row44.means).acts,
  List.forall_mem_cons.2 ⟨(avx512y.verify_row44_0.means).acts,
  List.forall_mem_cons.2 ⟨(avx512y.verify_row44_1.means avx512y.verify_row44_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.verify_row44_2.means avx512y.verify_row44_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.verify_row44_3.means avx512y.verify_row44_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.z_ntt65.means).acts,
  List.forall_mem_cons.2 ⟨(avx512y.key_row65.means).acts,
  List.forall_mem_cons.2 ⟨(avx512y.commit_row65.means).acts,
  List.forall_mem_cons.2 ⟨(avx512y.verify_row65_0.means).acts,
  List.forall_mem_cons.2 ⟨(avx512y.verify_row65_1.means avx512y.verify_row65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.verify_row65_2.means avx512y.verify_row65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.verify_row65_3.means avx512y.verify_row65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.verify_row65_4.means avx512y.verify_row65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.verify_row65_5.means avx512y.verify_row65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.z_ntt87.means).acts,
  List.forall_mem_cons.2 ⟨(avx512y.key_row87.means).acts,
  List.forall_mem_cons.2 ⟨(avx512y.commit_row87.means).acts,
  List.forall_mem_cons.2 ⟨(avx512y.verify_row87_0.means).acts,
  List.forall_mem_cons.2 ⟨(avx512y.verify_row87_1.means avx512y.verify_row87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.verify_row87_2.means avx512y.verify_row87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.verify_row87_3.means avx512y.verify_row87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.verify_row87_4.means avx512y.verify_row87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.verify_row87_5.means avx512y.verify_row87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.verify_row87_6.means avx512y.verify_row87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.verify_row87_7.means avx512y.verify_row87_0.c0.met).acts,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) (List.all_eq_true.2 rings_avx512y_8.real)
end PQ.Dsa
