import Proof.Keccak.Routines.One136Neon
import Proof.Keccak.Routines.One168Neon
import Proof.Keccak.Routines.Run3Neon
import Proof.Keccak.Routines.Run4Neon
import Proof.Top.Pools
import Proof.Top.Backs
namespace PQ.Top
open PQ.Keccak PQ.Code
theorem neonPool.real0 : Family.real (.absorbs true 192 17) keccak_neon = true := by decide +kernel
theorem neonPool.real1 : Family.real (.absorbs true 192 21) keccak_neon = true := by decide +kernel
theorem neonPool.real2 : Family.real (.runs (neon) 256 3 []) keccak_neon = true := by decide +kernel
theorem neonPool.real3 : Family.real (.runs (neon) 256 4 []) keccak_neon = true := by decide +kernel
theorem neonPool_acts {asm : List Isa.Core.Program} (hneon : keccak_neon ∈ asm) : ∀ e ∈ callsOf neonPool, ∃ p ∈ asm, Callable p e.1 (e.2.1.meaning e.2.2).sig ∧ PQ.Acts p e.1 (e.2.1.meaning e.2.2) :=
  callsOf_acts <|
  List.forall_mem_cons.2 ⟨⟨_, hneon, neonPool.real0, One136Neon.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, hneon, neonPool.real1, One168Neon.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, hneon, neonPool.real2, Run3Neon.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, hneon, neonPool.real3, Run4Neon.holds⟩,
  List.forall_mem_nil _⟩⟩⟩⟩
end PQ.Top
