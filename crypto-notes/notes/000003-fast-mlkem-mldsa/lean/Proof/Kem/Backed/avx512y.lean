import Proof.Kem.Backed.avx512yFile
import Proof.Top.Pools.avx512y
import Proof.Top.Wipes
namespace PQ.Kem
open PQ.Code
theorem avx512y_backed {asm : List Isa.Core.Program} (h0 : kem_avx512y ∈ asm) (h1 : keccak_avx512y ∈ asm) (h2 : edge_x86 ∈ asm) : avx512yBuild.Backed asm where
  calls := (avx512y_listed h0).append (.pool (by decide +kernel) (Top.avx512yPool_acts h1))
  wipe := ⟨_, h2, Top.wipe_avx2_has⟩
  sane := by decide +kernel
end PQ.Kem
