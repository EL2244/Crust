import Proof.Keccak.Routines.Seed4Avx2
import Proof.Keccak.Routines.Seed8Avx2
import Proof.Keccak.Routines.Run4Avx2Skip1
import Proof.Keccak.Routines.Run4Avx2
import Proof.Keccak.Routines.Run1Avx2
import Proof.Keccak.Routines.Chain1Avx2
import Proof.Keccak.Routines.One136Avx2
import Proof.Keccak.Routines.One168Avx2
import Proof.Top.Pools
import Proof.Top.Backs
namespace PQ.Top
open PQ.Keccak PQ.Code
theorem avx2Pool.real0 : Family.real (.seeds 4 4) keccak_avx2 = true := by decide +kernel
theorem avx2Pool.real1 : Family.real (.seeds 4 8) keccak_avx2 = true := by decide +kernel
theorem avx2Pool.real2 : Family.real (.skips (sideBySide 4) 8 4 1 [0, 1]) keccak_avx2 = true := by decide +kernel
theorem avx2Pool.real3 : Family.real (.runs (sideBySide 4) 8 4 []) keccak_avx2 = true := by decide +kernel
theorem avx2Pool.real4 : Family.real (.runs withSpare 56 1 (List.range' 100 25)) keccak_avx2 = true := by decide +kernel
theorem avx2Pool.real5 : Family.real (.chains withSpare 56 1 (List.range' 100 25)) keccak_avx2 = true := by decide +kernel
theorem avx2Pool.real6 : Family.real (.absorbs false 56 17) keccak_avx2 = true := by decide +kernel
theorem avx2Pool.real7 : Family.real (.absorbs false 56 21) keccak_avx2 = true := by decide +kernel
theorem avx2Pool_acts {asm : List Isa.Core.Program} (havx2 : keccak_avx2 ∈ asm) : ∀ e ∈ callsOf avx2Pool, ∃ p ∈ asm, Callable p e.1 (e.2.1.meaning e.2.2).sig ∧ PQ.Acts p e.1 (e.2.1.meaning e.2.2) :=
  callsOf_acts <|
  List.forall_mem_cons.2 ⟨⟨_, havx2, avx2Pool.real0, Seed4Avx2.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx2, avx2Pool.real1, Seed8Avx2.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx2, avx2Pool.real2, Run4Avx2Skip1.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx2, avx2Pool.real3, Run4Avx2.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx2, avx2Pool.real4, Run1Avx2.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx2, avx2Pool.real5, Chain1Avx2.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx2, avx2Pool.real6, One136Avx2.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx2, avx2Pool.real7, One168Avx2.holds⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩
end PQ.Top
