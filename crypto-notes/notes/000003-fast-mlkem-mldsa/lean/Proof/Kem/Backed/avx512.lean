import Proof.Kem.Backed.avx512File
import Proof.Top.Pools.avx512
import Proof.Top.Wipes
namespace PQ.Kem
open PQ.Code
theorem avx512_backed {asm : List Isa.Core.Program} (h0 : kem_avx512 ∈ asm) (h1 : keccak_avx512 ∈ asm) (h2 : edge_avx512 ∈ asm) : avx512Build.Backed asm where
  calls := (avx512_listed h0).append (.pool (by decide +kernel) (Top.avx512Pool_acts h1))
  wipe := ⟨_, h2, Top.wipe_avx512_has⟩
  sane := by decide +kernel
end PQ.Kem
