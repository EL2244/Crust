import Proof.Stack.Command
import Gen.Asm.Files
import Proof.Code.dsa_avx2
import Proof.Code.dsa_avx512
import Proof.Code.dsa_avx512y
import Proof.Code.EdgeX86
import Proof.Code.KeccakAvx2
import Proof.Code.KeccakAvx512
import Proof.Code.KeccakAvx512y
import Proof.Code.KeccakZen
import Proof.Code.kem_avx2
import Proof.Code.kem_avx512
import Proof.Code.kem_avx512y
namespace PQ.Stack
open PQ.Code

stack_check dsa_avx2_ok dsa_avx2 false (modes false) routineName
stack_check dsa_avx512_ok dsa_avx512 false (modes false) routineName
stack_check dsa_avx512y_ok dsa_avx512y false (modes false) routineName
stack_check edge_avx512_ok edge_avx512 false (modes false) routineName
stack_check edge_x86_ok edge_x86 false (modes false) routineName
stack_check keccak_avx2_ok keccak_avx2 false (modes false) routineName
stack_check keccak_avx512_ok keccak_avx512 false (modes false) routineName
stack_check keccak_avx512y_ok keccak_avx512y false (modes false) routineName
stack_check keccak_zen_ok keccak_zen false (modes false) routineName
stack_check kem_avx2_ok kem_avx2 false (modes false) routineName
stack_check kem_avx512_ok kem_avx512 false (modes false) routineName
stack_check kem_avx512y_ok kem_avx512y false (modes false) routineName
stack_check x86_edges edge_x86 false [] Edge.x86Names.contains

theorem x86 : (∀ p ∈ Top.x86Files, ∀ f, routineName f → FramedRoutine p false f) ∧ (∀ f ∈ Edge.x86Names, FramedEdge edge_x86 false f) ∧
    FramedCopy edge_x86 false "fastpq_edge_copy_avx2" := by
  refine ⟨?_, fun f m => edge_framed (x86_edges f (List.contains_iff_mem.2 m)), copy_framed (edge_x86_ok _ (by decide +kernel))⟩
  simp only [Top.x86Files, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨fun f w => routine_framed (dsa_avx2_ok f w),
    fun f w => routine_framed (dsa_avx512_ok f w),
    fun f w => routine_framed (dsa_avx512y_ok f w),
    fun f w => routine_framed (edge_avx512_ok f w),
    fun f w => routine_framed (edge_x86_ok f w),
    fun f w => routine_framed (keccak_avx2_ok f w),
    fun f w => routine_framed (keccak_avx512_ok f w),
    fun f w => routine_framed (keccak_avx512y_ok f w),
    fun f w => routine_framed (keccak_zen_ok f w),
    fun f w => routine_framed (kem_avx2_ok f w),
    fun f w => routine_framed (kem_avx512_ok f w),
    fun f w => routine_framed (kem_avx512y_ok f w)⟩

end PQ.Stack
