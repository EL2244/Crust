import Proof.Keccak.Routines.Seed4Avx512y
import Proof.Keccak.Routines.Seed8Avx512y
import Proof.Keccak.Routines.Run4Avx512ySkip1
import Proof.Keccak.Routines.Run4Avx512ySkip2
import Proof.Keccak.Routines.Run4Avx512ySkip3
import Proof.Keccak.Routines.Run4Avx512y
import Proof.Keccak.Routines.Run1Avx512y
import Proof.Keccak.Routines.Chain1Avx512y
import Proof.Keccak.Routines.One136Avx512y
import Proof.Keccak.Routines.One168Avx512y
import Proof.Top.Pools
import Proof.Top.Backs
namespace PQ.Top
open PQ.Keccak PQ.Code
theorem avx512yPool.real0 : Family.real (.seeds 4 4) keccak_avx512y = true := by decide +kernel
theorem avx512yPool.real1 : Family.real (.seeds 4 8) keccak_avx512y = true := by decide +kernel
theorem avx512yPool.real2 : Family.real (.skips (sideBySide 4) 8 4 1 [0]) keccak_avx512y = true := by decide +kernel
theorem avx512yPool.real3 : Family.real (.skips (sideBySide 4) 8 4 2 [1]) keccak_avx512y = true := by decide +kernel
theorem avx512yPool.real4 : Family.real (.skips (sideBySide 4) 8 4 3 [0, 1]) keccak_avx512y = true := by decide +kernel
theorem avx512yPool.real5 : Family.real (.runs (sideBySide 4) 8 4 []) keccak_avx512y = true := by decide +kernel
theorem avx512yPool.real6 : Family.real (.runs (sideBySide 4) 8 1 []) keccak_avx512y = true := by decide +kernel
theorem avx512yPool.real7 : Family.real (.chains (sideBySide 4) 8 1 []) keccak_avx512y = true := by decide +kernel
theorem avx512yPool.real8 : Family.real (.absorbs false 8 17) keccak_avx512y = true := by decide +kernel
theorem avx512yPool.real9 : Family.real (.absorbs false 8 21) keccak_avx512y = true := by decide +kernel
theorem avx512yPool_acts {asm : List Isa.Core.Program} (havx512y : keccak_avx512y ∈ asm) : ∀ e ∈ callsOf avx512yPool, ∃ p ∈ asm, Callable p e.1 (e.2.1.meaning e.2.2).sig ∧ PQ.Acts p e.1 (e.2.1.meaning e.2.2) :=
  callsOf_acts <|
  List.forall_mem_cons.2 ⟨⟨_, havx512y, avx512yPool.real0, Seed4Avx512y.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx512y, avx512yPool.real1, Seed8Avx512y.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx512y, avx512yPool.real2, Run4Avx512ySkip1.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx512y, avx512yPool.real3, Run4Avx512ySkip2.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx512y, avx512yPool.real4, Run4Avx512ySkip3.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx512y, avx512yPool.real5, Run4Avx512y.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx512y, avx512yPool.real6, Run1Avx512y.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx512y, avx512yPool.real7, Chain1Avx512y.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx512y, avx512yPool.real8, One136Avx512y.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx512y, avx512yPool.real9, One168Avx512y.holds⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end PQ.Top
