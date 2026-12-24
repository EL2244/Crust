import Proof.Kem.Backed.avx2File
import Proof.Top.Pools.avx2
import Proof.Top.Wipes
namespace PQ.Kem
open PQ.Code
theorem avx2_backed {asm : List Isa.Core.Program} (h0 : kem_avx2 ∈ asm) (h1 : keccak_avx2 ∈ asm) (h2 : edge_x86 ∈ asm) : avx2Build.Backed asm where
  calls := (avx2_listed h0).append (.pool (by decide +kernel) (Top.avx2Pool_acts h1))
  wipe := ⟨_, h2, Top.wipe_avx2_has⟩
  sane := by decide +kernel
end PQ.Kem
