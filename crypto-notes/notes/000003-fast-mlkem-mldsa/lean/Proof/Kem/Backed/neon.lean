import Proof.Kem.Backed.neonFile
import Proof.Top.Pools.neon
import Proof.Top.Wipes
namespace PQ.Kem
open PQ.Code
theorem neon_backed {asm : List Isa.Core.Program} (h0 : kem_neon ∈ asm) (h1 : keccak_neon ∈ asm) (h2 : edge_a64 ∈ asm) : neonBuild.Backed asm where
  calls := (neon_listed h0).append (.pool (by decide +kernel) (Top.neonPool_acts h1))
  wipe := ⟨_, h2, Top.wipe_neon_has⟩
  sane := by decide +kernel
end PQ.Kem
