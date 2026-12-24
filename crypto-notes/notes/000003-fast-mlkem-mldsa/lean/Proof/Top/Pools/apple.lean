import Proof.Keccak.Routines.One136Apple
import Proof.Keccak.Routines.One168Apple
import Proof.Keccak.Routines.Chain1Apple
import Proof.Keccak.Routines.Run2Apple
import Proof.Keccak.Routines.Run3Apple
import Proof.Top.Pools
import Proof.Top.Backs
namespace PQ.Top
open PQ.Keccak PQ.Code
theorem applePool.real0 : Family.real (.absorbs true 176 17) keccak_apple = true := by decide +kernel
theorem applePool.real1 : Family.real (.absorbs true 176 21) keccak_apple = true := by decide +kernel
theorem applePool.real2 : Family.real (.chains (apple) 176 1 (apple.places 1)) keccak_apple = true := by decide +kernel
theorem applePool.real3 : Family.real (.runs (apple) 176 2 []) keccak_apple = true := by decide +kernel
theorem applePool.real4 : Family.real (.runs (apple) 256 3 []) keccak_apple = true := by decide +kernel
theorem applePool_acts {asm : List Isa.Core.Program} (happle : keccak_apple ∈ asm) : ∀ e ∈ callsOf applePool, ∃ p ∈ asm, Callable p e.1 (e.2.1.meaning e.2.2).sig ∧ PQ.Acts p e.1 (e.2.1.meaning e.2.2) :=
  callsOf_acts <|
  List.forall_mem_cons.2 ⟨⟨_, happle, applePool.real0, One136Apple.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, happle, applePool.real1, One168Apple.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, happle, applePool.real2, Chain1Apple.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, happle, applePool.real3, Run2Apple.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, happle, applePool.real4, Run3Apple.holds⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩
end PQ.Top
