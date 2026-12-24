import Proof.Dsa.Backed.termed_avx512_16.Real
import Proof.Sample.Acts
import Proof.Dsa.avx512.prepare_t0
import Proof.Dsa.avx512.windows2
import Proof.Dsa.avx512.windows4
import Proof.Dsa.avx512.hint44_0
import Proof.Dsa.avx512.hint44_1
import Proof.Dsa.avx512.hint44_2
import Proof.Dsa.avx512.hint44_3
import Proof.Dsa.avx512.r0_44_0
import Proof.Dsa.avx512.r0_44_1
import Proof.Dsa.avx512.r0_44_2
import Proof.Dsa.avx512.r0_44_3
import Proof.Dsa.avx512.z_44_0
import Proof.Dsa.avx512.z_44_1
import Proof.Dsa.avx512.z_44_2
import Proof.Dsa.avx512.z_44_3
import Proof.Dsa.avx512.hint65_0
import Proof.Dsa.avx512.hint65_1
import Proof.Dsa.avx512.hint65_2
import Proof.Dsa.avx512.hint65_3
import Proof.Dsa.avx512.hint65_4
import Proof.Dsa.avx512.hint65_5
import Proof.Dsa.avx512.r0_65_0
import Proof.Dsa.avx512.r0_65_1
import Proof.Dsa.avx512.r0_65_2
import Proof.Dsa.avx512.r0_65_3
import Proof.Dsa.avx512.r0_65_4
import Proof.Dsa.avx512.r0_65_5
import Proof.Dsa.avx512.z_65_0
import Proof.Dsa.avx512.z_65_1
import Proof.Dsa.avx512.z_65_2
import Proof.Dsa.avx512.z_65_3
import Proof.Dsa.avx512.z_65_4
import Proof.Dsa.avx512.hint87_0
import Proof.Dsa.avx512.hint87_1
import Proof.Dsa.avx512.hint87_2
import Proof.Dsa.avx512.hint87_3
import Proof.Dsa.avx512.hint87_4
import Proof.Dsa.avx512.hint87_5
import Proof.Dsa.avx512.hint87_6
import Proof.Dsa.avx512.hint87_7
import Proof.Dsa.avx512.r0_87_0
import Proof.Dsa.avx512.r0_87_1
import Proof.Dsa.avx512.r0_87_2
import Proof.Dsa.avx512.r0_87_3
import Proof.Dsa.avx512.r0_87_4
import Proof.Dsa.avx512.r0_87_5
import Proof.Dsa.avx512.r0_87_6
import Proof.Dsa.avx512.r0_87_7
import Proof.Dsa.avx512.z_87_0
import Proof.Dsa.avx512.z_87_1
import Proof.Dsa.avx512.z_87_2
import Proof.Dsa.avx512.z_87_3
import Proof.Dsa.avx512.z_87_4
import Proof.Dsa.avx512.z_87_5
import Proof.Dsa.avx512.z_87_6
namespace PQ.Dsa
theorem termed_avx512_16 {asm} : Code.dsa_avx512 ∈ asm → Listed asm (x86 16).target 64 (termed "avx512") :=
  .of (termed_avx512_16.eq ▸ List.forall_mem_cons.2 ⟨(avx512.prepare_t0.means).acts,
  List.forall_mem_cons.2 ⟨(avx512.windows2.means).acts,
  List.forall_mem_cons.2 ⟨(avx512.windows4.means).acts,
  List.forall_mem_cons.2 ⟨(avx512.hint44_0.means).acts,
  List.forall_mem_cons.2 ⟨(avx512.hint44_1.means avx512.hint44_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.hint44_2.means avx512.hint44_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.hint44_3.means avx512.hint44_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.r0_44_0.means).acts,
  List.forall_mem_cons.2 ⟨(avx512.r0_44_1.means avx512.r0_44_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.r0_44_2.means avx512.r0_44_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.r0_44_3.means avx512.r0_44_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.z_44_0.means).acts,
  List.forall_mem_cons.2 ⟨(avx512.z_44_1.means avx512.z_44_0.c0.met avx512.z_44_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.z_44_2.means avx512.z_44_0.c0.met avx512.z_44_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.z_44_3.means avx512.z_44_0.c0.met avx512.z_44_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.hint65_0.means).acts,
  List.forall_mem_cons.2 ⟨(avx512.hint65_1.means avx512.hint65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.hint65_2.means avx512.hint65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.hint65_3.means avx512.hint65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.hint65_4.means avx512.hint65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.hint65_5.means avx512.hint65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.r0_65_0.means).acts,
  List.forall_mem_cons.2 ⟨(avx512.r0_65_1.means avx512.r0_65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.r0_65_2.means avx512.r0_65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.r0_65_3.means avx512.r0_65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.r0_65_4.means avx512.r0_65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.r0_65_5.means avx512.r0_65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.z_65_0.means).acts,
  List.forall_mem_cons.2 ⟨(avx512.z_65_1.means avx512.z_65_0.c0.met avx512.z_65_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.z_65_2.means avx512.z_65_0.c0.met avx512.z_65_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.z_65_3.means avx512.z_65_0.c0.met avx512.z_65_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.z_65_4.means avx512.z_65_0.c0.met avx512.z_65_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.hint87_0.means).acts,
  List.forall_mem_cons.2 ⟨(avx512.hint87_1.means avx512.hint87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.hint87_2.means avx512.hint87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.hint87_3.means avx512.hint87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.hint87_4.means avx512.hint87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.hint87_5.means avx512.hint87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.hint87_6.means avx512.hint87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.hint87_7.means avx512.hint87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.r0_87_0.means).acts,
  List.forall_mem_cons.2 ⟨(avx512.r0_87_1.means avx512.r0_87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.r0_87_2.means avx512.r0_87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.r0_87_3.means avx512.r0_87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.r0_87_4.means avx512.r0_87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.r0_87_5.means avx512.r0_87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.r0_87_6.means avx512.r0_87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.r0_87_7.means avx512.r0_87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.z_87_0.means).acts,
  List.forall_mem_cons.2 ⟨(avx512.z_87_1.means avx512.z_87_0.c0.met avx512.z_87_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.z_87_2.means avx512.z_87_0.c0.met avx512.z_87_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.z_87_3.means avx512.z_87_0.c0.met avx512.z_87_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.z_87_4.means avx512.z_87_0.c0.met avx512.z_87_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.z_87_5.means avx512.z_87_0.c0.met avx512.z_87_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(avx512.z_87_6.means avx512.z_87_0.c0.met avx512.z_87_0.c1.met).acts,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) (List.all_eq_true.2 termed_avx512_16.real)
end PQ.Dsa
