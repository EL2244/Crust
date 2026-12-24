import Proof.Kem.Backed.neonFile
import Proof.Top.Pools.v2
import Proof.Top.Wipes
namespace PQ.Kem
open PQ.Code
theorem v2_backed {asm : List Isa.Core.Program} (h0 : kem_neon ∈ asm) (h1 : keccak_v2 ∈ asm) (h2 : edge_a64 ∈ asm) : v2Build.Backed asm where
  calls := (neon_listed h0).append (.pool (by decide +kernel) (Top.v2Pool_acts h1))
  wipe := ⟨_, h2, Top.wipe_neon_has⟩
  sane := by decide +kernel
end PQ.Kem
