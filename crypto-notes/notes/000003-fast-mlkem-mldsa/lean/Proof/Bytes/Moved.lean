import Gen.Asm.Objects
import Proof.Bytes.dsa_avx2.Moves
import Proof.Bytes.dsa_avx512.Moves
import Proof.Bytes.dsa_avx512y.Moves
import Proof.Bytes.edge_avx512.Moves
import Proof.Bytes.edge_x86.Moves
import Proof.Bytes.keccak_avx2.Moves
import Proof.Bytes.keccak_avx512.Moves
import Proof.Bytes.keccak_avx512y.Moves
import Proof.Bytes.keccak_zen.Moves
import Proof.Bytes.kem_avx2.Moves
import Proof.Bytes.kem_avx512.Moves
import Proof.Bytes.kem_avx512y.Moves
namespace PQ.Bytes
theorem moves : ∀ x ∈ Top.objects, Moves x := by
  simp only [Top.objects, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨dsa_avx2.moves, dsa_avx512.moves, dsa_avx512y.moves, edge_avx512.moves, edge_x86.moves, keccak_avx2.moves, keccak_avx512.moves, keccak_avx512y.moves, keccak_zen.moves, kem_avx2.moves, kem_avx512.moves, kem_avx512y.moves, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
end PQ.Bytes
