import Proof.Stack.Command
import Gen.Asm.Files
import Proof.Code.dsa_neon
import Proof.Code.dsa_sample_neon
import Proof.Code.dsa_wide
import Proof.Code.dsa_windows
import Proof.Code.EdgeA64
import Proof.Code.KeccakApple
import Proof.Code.KeccakNeon
import Proof.Code.KeccakSha3
import Proof.Code.KeccakV2
import Proof.Code.kem_neon
namespace PQ.Stack
open PQ.Code

stack_check dsa_neon_ok dsa_neon true (modes true) routineName
stack_check dsa_sample_neon_ok dsa_sample_neon true (modes true) routineName
stack_check dsa_wide_ok dsa_wide true (modes true) routineName
stack_check dsa_windows_ok dsa_windows true (modes true) routineName
stack_check edge_a64_ok edge_a64 true (modes true) routineName
stack_check keccak_apple_ok keccak_apple true (modes true) routineName
stack_check keccak_neon_ok keccak_neon true (modes true) routineName
stack_check keccak_sha3_ok keccak_sha3 true (modes true) routineName
stack_check keccak_v2_ok keccak_v2 true (modes true) routineName
stack_check kem_neon_ok kem_neon true (modes true) routineName
stack_check a64_edges edge_a64 true [Isa.A64.xLoc 18] Edge.a64Names.contains

theorem a64 : (∀ p ∈ Top.a64Files, ∀ f, routineName f → FramedRoutine p true f) ∧ (∀ f ∈ Edge.a64Names, FramedEdge edge_a64 true f) ∧
    FramedCopy edge_a64 true "fastpq_edge_copy_neon" := by
  refine ⟨?_, fun f m => edge_framed (a64_edges f (List.contains_iff_mem.2 m)), copy_framed (edge_a64_ok _ (by decide +kernel))⟩
  simp only [Top.a64Files, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨fun f w => routine_framed (dsa_neon_ok f w),
    fun f w => routine_framed (dsa_sample_neon_ok f w),
    fun f w => routine_framed (dsa_wide_ok f w),
    fun f w => routine_framed (dsa_windows_ok f w),
    fun f w => routine_framed (edge_a64_ok f w),
    fun f w => routine_framed (keccak_apple_ok f w),
    fun f w => routine_framed (keccak_neon_ok f w),
    fun f w => routine_framed (keccak_sha3_ok f w),
    fun f w => routine_framed (keccak_v2_ok f w),
    fun f w => routine_framed (kem_neon_ok f w)⟩

end PQ.Stack
