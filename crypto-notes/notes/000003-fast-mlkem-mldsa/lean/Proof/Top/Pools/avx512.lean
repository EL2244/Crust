import Proof.Keccak.Routines.Seed4Avx512
import Proof.Keccak.Routines.Seed8Avx512
import Proof.Keccak.Routines.Run8Avx512Skip1
import Proof.Keccak.Routines.Run8Avx512Skip2
import Proof.Keccak.Routines.Run8Avx512Skip3
import Proof.Keccak.Routines.Run8Avx512
import Proof.Keccak.Routines.Run4Avx512Skip1
import Proof.Keccak.Routines.Run4Avx512Skip2
import Proof.Keccak.Routines.Run4Avx512Skip3
import Proof.Keccak.Routines.Run4Avx512
import Proof.Keccak.Routines.Run1Avx512
import Proof.Keccak.Routines.Chain1Avx512
import Proof.Keccak.Routines.One136Avx512
import Proof.Keccak.Routines.One168Avx512
import Proof.Top.Pools
import Proof.Top.Backs
namespace PQ.Top
open PQ.Keccak PQ.Code
theorem avx512Pool.real0 : Family.real (.seeds 8 4) keccak_avx512 = true := by decide +kernel
theorem avx512Pool.real1 : Family.real (.seeds 8 8) keccak_avx512 = true := by decide +kernel
theorem avx512Pool.real2 : Family.real (.skips (sideBySide 8) 8 8 1 [0]) keccak_avx512 = true := by decide +kernel
theorem avx512Pool.real3 : Family.real (.skips (sideBySide 8) 8 8 2 [1]) keccak_avx512 = true := by decide +kernel
theorem avx512Pool.real4 : Family.real (.skips (sideBySide 8) 8 8 3 [0, 1]) keccak_avx512 = true := by decide +kernel
theorem avx512Pool.real5 : Family.real (.runs (sideBySide 8) 8 8 []) keccak_avx512 = true := by decide +kernel
theorem avx512Pool.real6 : Family.real (.skips (sideBySide 8) 8 4 1 [0]) keccak_avx512 = true := by decide +kernel
theorem avx512Pool.real7 : Family.real (.skips (sideBySide 8) 8 4 2 [1]) keccak_avx512 = true := by decide +kernel
theorem avx512Pool.real8 : Family.real (.skips (sideBySide 8) 8 4 3 [0, 1]) keccak_avx512 = true := by decide +kernel
theorem avx512Pool.real9 : Family.real (.runs (sideBySide 8) 8 4 []) keccak_avx512 = true := by decide +kernel
theorem avx512Pool.real10 : Family.real (.runs (sideBySide 8) 8 1 []) keccak_avx512 = true := by decide +kernel
theorem avx512Pool.real11 : Family.real (.chains (sideBySide 8) 8 1 []) keccak_avx512 = true := by decide +kernel
theorem avx512Pool.real12 : Family.real (.absorbs false 8 17) keccak_avx512 = true := by decide +kernel
theorem avx512Pool.real13 : Family.real (.absorbs false 8 21) keccak_avx512 = true := by decide +kernel
theorem avx512Pool_acts {asm : List Isa.Core.Program} (havx512 : keccak_avx512 ∈ asm) : ∀ e ∈ callsOf avx512Pool, ∃ p ∈ asm, Callable p e.1 (e.2.1.meaning e.2.2).sig ∧ PQ.Acts p e.1 (e.2.1.meaning e.2.2) :=
  callsOf_acts <|
  List.forall_mem_cons.2 ⟨⟨_, havx512, avx512Pool.real0, Seed4Avx512.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx512, avx512Pool.real1, Seed8Avx512.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx512, avx512Pool.real2, Run8Avx512Skip1.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx512, avx512Pool.real3, Run8Avx512Skip2.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx512, avx512Pool.real4, Run8Avx512Skip3.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx512, avx512Pool.real5, Run8Avx512.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx512, avx512Pool.real6, Run4Avx512Skip1.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx512, avx512Pool.real7, Run4Avx512Skip2.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx512, avx512Pool.real8, Run4Avx512Skip3.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx512, avx512Pool.real9, Run4Avx512.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx512, avx512Pool.real10, Run1Avx512.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx512, avx512Pool.real11, Chain1Avx512.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx512, avx512Pool.real12, One136Avx512.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx512, avx512Pool.real13, One168Avx512.holds⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end PQ.Top
