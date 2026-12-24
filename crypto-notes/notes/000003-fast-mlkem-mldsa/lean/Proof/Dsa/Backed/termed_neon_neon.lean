import Proof.Dsa.Backed.termed_neon_neon.Real
import Proof.Sample.Acts
import Proof.Dsa.neon.prepare_t0
import Proof.Dsa.neon.windows2
import Proof.Dsa.neon.windows4
import Proof.Dsa.neon.hint44_0
import Proof.Dsa.neon.hint44_1
import Proof.Dsa.neon.hint44_2
import Proof.Dsa.neon.hint44_3
import Proof.Dsa.neon.r0_44_0
import Proof.Dsa.neon.r0_44_1
import Proof.Dsa.neon.r0_44_2
import Proof.Dsa.neon.r0_44_3
import Proof.Dsa.neon.z_44_0
import Proof.Dsa.neon.z_44_1
import Proof.Dsa.neon.z_44_2
import Proof.Dsa.neon.z_44_3
import Proof.Dsa.neon.hint65_0
import Proof.Dsa.neon.hint65_1
import Proof.Dsa.neon.hint65_2
import Proof.Dsa.neon.hint65_3
import Proof.Dsa.neon.hint65_4
import Proof.Dsa.neon.hint65_5
import Proof.Dsa.neon.r0_65_0
import Proof.Dsa.neon.r0_65_1
import Proof.Dsa.neon.r0_65_2
import Proof.Dsa.neon.r0_65_3
import Proof.Dsa.neon.r0_65_4
import Proof.Dsa.neon.r0_65_5
import Proof.Dsa.neon.z_65_0
import Proof.Dsa.neon.z_65_1
import Proof.Dsa.neon.z_65_2
import Proof.Dsa.neon.z_65_3
import Proof.Dsa.neon.z_65_4
import Proof.Dsa.neon.hint87_0
import Proof.Dsa.neon.hint87_1
import Proof.Dsa.neon.hint87_2
import Proof.Dsa.neon.hint87_3
import Proof.Dsa.neon.hint87_4
import Proof.Dsa.neon.hint87_5
import Proof.Dsa.neon.hint87_6
import Proof.Dsa.neon.hint87_7
import Proof.Dsa.neon.r0_87_0
import Proof.Dsa.neon.r0_87_1
import Proof.Dsa.neon.r0_87_2
import Proof.Dsa.neon.r0_87_3
import Proof.Dsa.neon.r0_87_4
import Proof.Dsa.neon.r0_87_5
import Proof.Dsa.neon.r0_87_6
import Proof.Dsa.neon.r0_87_7
import Proof.Dsa.neon.z_87_0
import Proof.Dsa.neon.z_87_1
import Proof.Dsa.neon.z_87_2
import Proof.Dsa.neon.z_87_3
import Proof.Dsa.neon.z_87_4
import Proof.Dsa.neon.z_87_5
import Proof.Dsa.neon.z_87_6
namespace PQ.Dsa
theorem termed_neon_neon {asm} : Code.dsa_windows ∈ asm → Listed asm (neon).target 160 (termed "neon") :=
  .of (termed_neon_neon.eq ▸ List.forall_mem_cons.2 ⟨(neon.prepare_t0.means).acts,
  List.forall_mem_cons.2 ⟨(neon.windows2.means).acts,
  List.forall_mem_cons.2 ⟨(neon.windows4.means).acts,
  List.forall_mem_cons.2 ⟨(neon.hint44_0.means).acts,
  List.forall_mem_cons.2 ⟨(neon.hint44_1.means neon.hint44_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.hint44_2.means neon.hint44_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.hint44_3.means neon.hint44_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.r0_44_0.means).acts,
  List.forall_mem_cons.2 ⟨(neon.r0_44_1.means neon.r0_44_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.r0_44_2.means neon.r0_44_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.r0_44_3.means neon.r0_44_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.z_44_0.means).acts,
  List.forall_mem_cons.2 ⟨(neon.z_44_1.means neon.z_44_0.c0.met neon.z_44_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(neon.z_44_2.means neon.z_44_0.c0.met neon.z_44_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(neon.z_44_3.means neon.z_44_0.c0.met neon.z_44_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(neon.hint65_0.means).acts,
  List.forall_mem_cons.2 ⟨(neon.hint65_1.means neon.hint65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.hint65_2.means neon.hint65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.hint65_3.means neon.hint65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.hint65_4.means neon.hint65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.hint65_5.means neon.hint65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.r0_65_0.means).acts,
  List.forall_mem_cons.2 ⟨(neon.r0_65_1.means neon.r0_65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.r0_65_2.means neon.r0_65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.r0_65_3.means neon.r0_65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.r0_65_4.means neon.r0_65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.r0_65_5.means neon.r0_65_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.z_65_0.means).acts,
  List.forall_mem_cons.2 ⟨(neon.z_65_1.means neon.z_65_0.c0.met neon.z_65_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(neon.z_65_2.means neon.z_65_0.c0.met neon.z_65_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(neon.z_65_3.means neon.z_65_0.c0.met neon.z_65_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(neon.z_65_4.means neon.z_65_0.c0.met neon.z_65_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(neon.hint87_0.means).acts,
  List.forall_mem_cons.2 ⟨(neon.hint87_1.means neon.hint87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.hint87_2.means neon.hint87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.hint87_3.means neon.hint87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.hint87_4.means neon.hint87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.hint87_5.means neon.hint87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.hint87_6.means neon.hint87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.hint87_7.means neon.hint87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.r0_87_0.means).acts,
  List.forall_mem_cons.2 ⟨(neon.r0_87_1.means neon.r0_87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.r0_87_2.means neon.r0_87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.r0_87_3.means neon.r0_87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.r0_87_4.means neon.r0_87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.r0_87_5.means neon.r0_87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.r0_87_6.means neon.r0_87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.r0_87_7.means neon.r0_87_0.c0.met).acts,
  List.forall_mem_cons.2 ⟨(neon.z_87_0.means).acts,
  List.forall_mem_cons.2 ⟨(neon.z_87_1.means neon.z_87_0.c0.met neon.z_87_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(neon.z_87_2.means neon.z_87_0.c0.met neon.z_87_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(neon.z_87_3.means neon.z_87_0.c0.met neon.z_87_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(neon.z_87_4.means neon.z_87_0.c0.met neon.z_87_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(neon.z_87_5.means neon.z_87_0.c0.met neon.z_87_0.c1.met).acts,
  List.forall_mem_cons.2 ⟨(neon.z_87_6.means neon.z_87_0.c0.met neon.z_87_0.c1.met).acts,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) (List.all_eq_true.2 termed_neon_neon.real)
end PQ.Dsa
