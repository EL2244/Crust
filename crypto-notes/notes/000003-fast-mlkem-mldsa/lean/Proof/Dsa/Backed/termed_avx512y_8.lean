import Proof.Dsa.Backed.termed_avx512y_8.Real
import Proof.Sample.Acts
import Proof.Dsa.avx512y.prepare_t0
import Proof.Dsa.avx512y.windows2
import Proof.Dsa.avx512y.windows4
import Proof.Dsa.avx512y.hint44_0
import Proof.Dsa.avx512y.hint44_1
import Proof.Dsa.avx512y.hint44_2
import Proof.Dsa.avx512y.hint44_3
import Proof.Dsa.avx512y.r0_44_0
import Proof.Dsa.avx512y.r0_44_1
import Proof.Dsa.avx512y.r0_44_2
import Proof.Dsa.avx512y.r0_44_3
import Proof.Dsa.avx512y.z_44_0
import Proof.Dsa.avx512y.z_44_1
import Proof.Dsa.avx512y.z_44_2
import Proof.Dsa.avx512y.z_44_3
import Proof.Dsa.avx512y.hint65_0
import Proof.Dsa.avx512y.hint65_1
import Proof.Dsa.avx512y.hint65_2
import Proof.Dsa.avx512y.hint65_3
import Proof.Dsa.avx512y.hint65_4
import Proof.Dsa.avx512y.hint65_5
import Proof.Dsa.avx512y.r0_65_0
import Proof.Dsa.avx512y.r0_65_1
import Proof.Dsa.avx512y.r0_65_2
import Proof.Dsa.avx512y.r0_65_3
import Proof.Dsa.avx512y.r0_65_4
import Proof.Dsa.avx512y.r0_65_5
import Proof.Dsa.avx512y.z_65_0
import Proof.Dsa.avx512y.z_65_1
import Proof.Dsa.avx512y.z_65_2
import Proof.Dsa.avx512y.z_65_3
import Proof.Dsa.avx512y.z_65_4
import Proof.Dsa.avx512y.hint87_0
import Proof.Dsa.avx512y.hint87_1
import Proof.Dsa.avx512y.hint87_2
import Proof.Dsa.avx512y.hint87_3
import Proof.Dsa.avx512y.hint87_4
import Proof.Dsa.avx512y.hint87_5
import Proof.Dsa.avx512y.hint87_6
import Proof.Dsa.avx512y.hint87_7
import Proof.Dsa.avx512y.r0_87_0
import Proof.Dsa.avx512y.r0_87_1
import Proof.Dsa.avx512y.r0_87_2
import Proof.Dsa.avx512y.r0_87_3
import Proof.Dsa.avx512y.r0_87_4
import Proof.Dsa.avx512y.r0_87_5
import Proof.Dsa.avx512y.r0_87_6
import Proof.Dsa.avx512y.r0_87_7
import Proof.Dsa.avx512y.z_87_0
import Proof.Dsa.avx512y.z_87_1
import Proof.Dsa.avx512y.z_87_2
import Proof.Dsa.avx512y.z_87_3
import Proof.Dsa.avx512y.z_87_4
import Proof.Dsa.avx512y.z_87_5
import Proof.Dsa.avx512y.z_87_6
namespace PQ.Dsa
theorem termed_avx512y_8 {asm} : Code.dsa_avx512y ∈ asm → Listed asm (x86 8).target 64 (termed "avx512y") :=
  .of (termed_avx512y_8.eq ▸ List.forall_mem_cons.2 ⟨(avx512y.prepare_t0.means).acts,
  List.forall_mem_cons.2 ⟨(avx512y.windows2.means).acts,
  List.forall_mem_cons.2 ⟨(avx512y.windows4.means).acts,
  List.forall_mem_cons.2 ⟨(avx512y.hint44_0.means).acts,
  List.forall_mem_cons.2 ⟨(avx512y.hint44_1.means avx512y.hint44_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.hint44_2.means avx512y.hint44_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.hint44_3.means avx512y.hint44_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.r0_44_0.means).acts,
  List.forall_mem_cons.2 ⟨(avx512y.r0_44_1.means avx512y.r0_44_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.r0_44_2.means avx512y.r0_44_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.r0_44_3.means avx512y.r0_44_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.z_44_0.means).acts,
  List.forall_mem_cons.2 ⟨(avx512y.z_44_1.means avx512y.z_44_0.c0.met avx512y.z_44_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.z_44_2.means avx512y.z_44_0.c0.met avx512y.z_44_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.z_44_3.means avx512y.z_44_0.c0.met avx512y.z_44_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.hint65_0.means).acts,
  List.forall_mem_cons.2 ⟨(avx512y.hint65_1.means avx512y.hint65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.hint65_2.means avx512y.hint65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.hint65_3.means avx512y.hint65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.hint65_4.means avx512y.hint65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.hint65_5.means avx512y.hint65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.r0_65_0.means).acts,
  List.forall_mem_cons.2 ⟨(avx512y.r0_65_1.means avx512y.r0_65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.r0_65_2.means avx512y.r0_65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.r0_65_3.means avx512y.r0_65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.r0_65_4.means avx512y.r0_65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.r0_65_5.means avx512y.r0_65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.z_65_0.means).acts,
  List.forall_mem_cons.2 ⟨(avx512y.z_65_1.means avx512y.z_65_0.c0.met avx512y.z_65_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.z_65_2.means avx512y.z_65_0.c0.met avx512y.z_65_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.z_65_3.means avx512y.z_65_0.c0.met avx512y.z_65_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.z_65_4.means avx512y.z_65_0.c0.met avx512y.z_65_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.hint87_0.means).acts,
  List.forall_mem_cons.2 ⟨(avx512y.hint87_1.means avx512y.hint87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.hint87_2.means avx512y.hint87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.hint87_3.means avx512y.hint87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.hint87_4.means avx512y.hint87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.hint87_5.means avx512y.hint87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.hint87_6.means avx512y.hint87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.hint87_7.means avx512y.hint87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.r0_87_0.means).acts,
  List.forall_mem_cons.2 ⟨(avx512y.r0_87_1.means avx512y.r0_87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.r0_87_2.means avx512y.r0_87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.r0_87_3.means avx512y.r0_87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.r0_87_4.means avx512y.r0_87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.r0_87_5.means avx512y.r0_87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.r0_87_6.means avx512y.r0_87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.r0_87_7.means avx512y.r0_87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.z_87_0.means).acts,
  List.forall_mem_cons.2 ⟨(avx512y.z_87_1.means avx512y.z_87_0.c0.met avx512y.z_87_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.z_87_2.means avx512y.z_87_0.c0.met avx512y.z_87_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.z_87_3.means avx512y.z_87_0.c0.met avx512y.z_87_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.z_87_4.means avx512y.z_87_0.c0.met avx512y.z_87_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.z_87_5.means avx512y.z_87_0.c0.met avx512y.z_87_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(avx512y.z_87_6.means avx512y.z_87_0.c0.met avx512y.z_87_0.c1.met).acts,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) (List.all_eq_true.2 termed_avx512y_8.real)
end PQ.Dsa
