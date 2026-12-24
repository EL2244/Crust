import Proof.Keccak.Routines.One136Sha3
import Proof.Keccak.Routines.One168Sha3
import Proof.Keccak.Routines.Run3Sha3
import Proof.Top.Pools
import Proof.Top.Backs
namespace PQ.Top
open PQ.Keccak PQ.Code
theorem sha3Pool.real0 : Family.real (.absorbs true 192 17) keccak_sha3 = true := by decide +kernel
theorem sha3Pool.real1 : Family.real (.absorbs true 192 21) keccak_sha3 = true := by decide +kernel
theorem sha3Pool.real2 : Family.real (.runs (sha3) 256 3 []) keccak_sha3 = true := by decide +kernel
theorem sha3Pool_acts {asm : List Isa.Core.Program} (hsha3 : keccak_sha3 ∈ asm) : ∀ e ∈ callsOf sha3Pool, ∃ p ∈ asm, Callable p e.1 (e.2.1.meaning e.2.2).sig ∧ PQ.Acts p e.1 (e.2.1.meaning e.2.2) :=
  callsOf_acts <|
  List.forall_mem_cons.2 ⟨⟨_, hsha3, sha3Pool.real0, One136Sha3.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, hsha3, sha3Pool.real1, One168Sha3.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, hsha3, sha3Pool.real2, Run3Sha3.holds⟩,
  List.forall_mem_nil _⟩⟩⟩
end PQ.Top
