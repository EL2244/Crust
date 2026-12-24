import Proof.Kem.Backed.avx512File
import Proof.Top.Pools.zen
import Proof.Top.Wipes
namespace PQ.Kem
open PQ.Code
theorem zen_backed {asm : List Isa.Core.Program} (h0 : kem_avx512 ∈ asm) (h1 : keccak_avx512 ∈ asm) (h2 : keccak_zen ∈ asm) (h3 : edge_avx512 ∈ asm) : zenBuild.Backed asm where
  calls := (avx512_listed h0).append (.pool (by decide +kernel) (Top.zenPool_acts h1 h2))
  wipe := ⟨_, h3, Top.wipe_avx512_has⟩
  sane := by decide +kernel
end PQ.Kem
