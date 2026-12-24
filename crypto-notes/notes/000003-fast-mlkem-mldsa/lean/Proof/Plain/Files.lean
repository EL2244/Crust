import Gen.Asm.Files
import Proof.Plain.dsa_neon
import Proof.Plain.dsa_sample_neon
import Proof.Plain.dsa_wide
import Proof.Plain.dsa_windows
import Proof.Plain.EdgeA64
import Proof.Plain.KeccakApple
import Proof.Plain.KeccakNeon
import Proof.Plain.KeccakSha3
import Proof.Plain.KeccakV2
import Proof.Plain.kem_neon
import Proof.Plain.dsa_avx2
import Proof.Plain.dsa_avx512
import Proof.Plain.dsa_avx512y
import Proof.Plain.EdgeX86
import Proof.Plain.KeccakAvx2
import Proof.Plain.KeccakAvx512
import Proof.Plain.KeccakAvx512y
import Proof.Plain.KeccakZen
import Proof.Plain.kem_avx2
import Proof.Plain.kem_avx512
import Proof.Plain.kem_avx512y
namespace PQ.Top
open PQ.Code
theorem plain : ∀ p ∈ x86Files ++ a64Files, ∀ i ∈ p.code, Plain i := by
  simp only [x86Files, a64Files, List.cons_append, List.nil_append, List.forall_mem_cons]
  exact ⟨dsa_avx2.plain, dsa_avx512.plain, dsa_avx512y.plain, edge_avx512.plain, edge_x86.plain, keccak_avx2.plain, keccak_avx512.plain, keccak_avx512y.plain, keccak_zen.plain, kem_avx2.plain, kem_avx512.plain, kem_avx512y.plain, dsa_neon.plain, dsa_sample_neon.plain, dsa_wide.plain, dsa_windows.plain, edge_a64.plain, keccak_apple.plain, keccak_neon.plain, keccak_sha3.plain, keccak_v2.plain, kem_neon.plain, nofun⟩
end PQ.Top
