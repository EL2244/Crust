import Proof.Kem.Backed.neonFile
import Proof.Top.Pools.sha3
import Proof.Top.Wipes
namespace PQ.Kem
open PQ.Code
theorem sha3_backed {asm : List Isa.Core.Program} (h0 : kem_neon ∈ asm) (h1 : keccak_sha3 ∈ asm) (h2 : edge_a64 ∈ asm) : sha3Build.Backed asm where
  calls := (neon_listed h0).append (.pool (by decide +kernel) (Top.sha3Pool_acts h1))
  wipe := ⟨_, h2, Top.wipe_neon_has⟩
  sane := by decide +kernel
end PQ.Kem
