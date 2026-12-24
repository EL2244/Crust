import Proof.Keccak.Routines.Seed4Avx512
import Proof.Keccak.Routines.Seed8Avx512
import Proof.Keccak.Routines.Run8ZenSkip1
import Proof.Keccak.Routines.Run8ZenSkip2
import Proof.Keccak.Routines.Run8ZenSkip3
import Proof.Keccak.Routines.Run8Zen
import Proof.Keccak.Routines.Run4ZenSkip1
import Proof.Keccak.Routines.Run4ZenSkip2
import Proof.Keccak.Routines.Run4ZenSkip3
import Proof.Keccak.Routines.Run4Zen
import Proof.Keccak.Routines.Run1Zen
import Proof.Keccak.Routines.Chain1Zen
import Proof.Keccak.Routines.One136Zen
import Proof.Keccak.Routines.One168Zen
import Proof.Top.Pools
import Proof.Top.Backs
namespace PQ.Top
open PQ.Keccak PQ.Code
theorem zenPool.real0 : Family.real (.seeds 8 4) keccak_avx512 = true := by decide +kernel
theorem zenPool.real1 : Family.real (.seeds 8 8) keccak_avx512 = true := by decide +kernel
theorem zenPool.real2 : Family.real (.skips (sideBySide 8) 8 8 1 [0]) keccak_zen = true := by decide +kernel
theorem zenPool.real3 : Family.real (.skips (sideBySide 8) 8 8 2 [1]) keccak_zen = true := by decide +kernel
theorem zenPool.real4 : Family.real (.skips (sideBySide 8) 8 8 3 [0, 1]) keccak_zen = true := by decide +kernel
theorem zenPool.real5 : Family.real (.runs (sideBySide 8) 8 8 []) keccak_zen = true := by decide +kernel
theorem zenPool.real6 : Family.real (.skips (sideBySide 8) 8 4 1 [0]) keccak_zen = true := by decide +kernel
theorem zenPool.real7 : Family.real (.skips (sideBySide 8) 8 4 2 [1]) keccak_zen = true := by decide +kernel
theorem zenPool.real8 : Family.real (.skips (sideBySide 8) 8 4 3 [0, 1]) keccak_zen = true := by decide +kernel
theorem zenPool.real9 : Family.real (.runs (sideBySide 8) 8 4 []) keccak_zen = true := by decide +kernel
theorem zenPool.real10 : Family.real (.runs (sideBySide 8) 8 1 []) keccak_zen = true := by decide +kernel
theorem zenPool.real11 : Family.real (.chains (sideBySide 8) 8 1 []) keccak_zen = true := by decide +kernel
theorem zenPool.real12 : Family.real (.absorbs false 8 17) keccak_zen = true := by decide +kernel
theorem zenPool.real13 : Family.real (.absorbs false 8 21) keccak_zen = true := by decide +kernel
theorem zenPool_acts {asm : List Isa.Core.Program} (havx512 : keccak_avx512 ∈ asm) (hzen : keccak_zen ∈ asm) : ∀ e ∈ callsOf zenPool, ∃ p ∈ asm, Callable p e.1 (e.2.1.meaning e.2.2).sig ∧ PQ.Acts p e.1 (e.2.1.meaning e.2.2) :=
  callsOf_acts <|
  List.forall_mem_cons.2 ⟨⟨_, havx512, zenPool.real0, Seed4Avx512.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, havx512, zenPool.real1, Seed8Avx512.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, hzen, zenPool.real2, Run8ZenSkip1.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, hzen, zenPool.real3, Run8ZenSkip2.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, hzen, zenPool.real4, Run8ZenSkip3.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, hzen, zenPool.real5, Run8Zen.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, hzen, zenPool.real6, Run4ZenSkip1.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, hzen, zenPool.real7, Run4ZenSkip2.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, hzen, zenPool.real8, Run4ZenSkip3.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, hzen, zenPool.real9, Run4Zen.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, hzen, zenPool.real10, Run1Zen.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, hzen, zenPool.real11, Chain1Zen.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, hzen, zenPool.real12, One136Zen.holds⟩,
  List.forall_mem_cons.2 ⟨⟨_, hzen, zenPool.real13, One168Zen.holds⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end PQ.Top
