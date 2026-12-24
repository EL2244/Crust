import Proof.Keccak.Routines.One136V2
import Proof.Keccak.Routines.One168V2
import Proof.Keccak.Routines.Run3V2
import Proof.Top.Pools
import Proof.Top.Backs
namespace PQ.Top
open PQ.Keccak PQ.Code
theorem v2Pool.real0 : Family.real (.absorbs true 192 17) keccak_v2 = true := by decide +kernel
theorem v2Pool.real1 : Family.real (.absorbs true 192 21) keccak_v2 = true := by decide +kernel
theorem v2Pool.real2 : Family.real (.runs (sha3) 256 3 []) keccak_v2 = true := by decide +kernel
theorem v2Pool_acts {asm : List Isa.Core.Program} (hv2 : keccak_v2 ∈ asm) : ∀ e ∈ callsOf v2Pool, ∃ p ∈ asm, Callable p e.1 (e.2.1.meaning e.2.2).sig ∧ PQ.Acts p e.1 (e.2.1.meaning e.2.2) :=
  callsOf_acts <|
  List.forall_mem_cons.2 ⟨⟨_, hv2, v2Pool.real0, One136V2.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, hv2, v2Pool.real1, One168V2.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, hv2, v2Pool.real2, Run3V2.holds⟩,
  List.forall_mem_nil _⟩⟩⟩
end PQ.Top
