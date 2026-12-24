import Proof.Keccak.Cert
import Proof.Keccak.Routines.KeccakPermute4Avx512yFor4
import Proof.Keccak.Skips
namespace PQ.Keccak.Run4Avx512ySkip3
open PQ.Code
keccak_routine case0 keccak_avx512y "fastpq_keccak_run4_avx512y" (skipSig (sideBySide 4) 8 4 3 1 136) (skipWant (sideBySide 4) 4 [0, 1] 1 136) after KeccakPermute4Avx512yFor4.pieces
keccak_routine case1 keccak_avx512y "fastpq_keccak_run4_avx512y" (skipSig (sideBySide 4) 8 4 3 1 168) (skipWant (sideBySide 4) 4 [0, 1] 1 168) after KeccakPermute4Avx512yFor4.pieces
keccak_routine case2 keccak_avx512y "fastpq_keccak_run4_avx512y" (skipSig (sideBySide 4) 8 4 3 2 136) (skipWant (sideBySide 4) 4 [0, 1] 2 136) after KeccakPermute4Avx512yFor4.pieces
keccak_routine case3 keccak_avx512y "fastpq_keccak_run4_avx512y" (skipSig (sideBySide 4) 8 4 3 2 168) (skipWant (sideBySide 4) 4 [0, 1] 2 168) after KeccakPermute4Avx512yFor4.pieces
keccak_routine case4 keccak_avx512y "fastpq_keccak_run4_avx512y" (skipSig (sideBySide 4) 8 4 3 3 136) (skipWant (sideBySide 4) 4 [0, 1] 3 136) after KeccakPermute4Avx512yFor4.pieces
keccak_routine case5 keccak_avx512y "fastpq_keccak_run4_avx512y" (skipSig (sideBySide 4) 8 4 3 3 168) (skipWant (sideBySide 4) 4 [0, 1] 3 168) after KeccakPermute4Avx512yFor4.pieces
keccak_routine case6 keccak_avx512y "fastpq_keccak_run4_avx512y" (skipSig (sideBySide 4) 8 4 3 4 136) (skipWant (sideBySide 4) 4 [0, 1] 4 136) after KeccakPermute4Avx512yFor4.pieces
keccak_routine case7 keccak_avx512y "fastpq_keccak_run4_avx512y" (skipSig (sideBySide 4) 8 4 3 4 168) (skipWant (sideBySide 4) 4 [0, 1] 4 168) after KeccakPermute4Avx512yFor4.pieces
keccak_routine case8 keccak_avx512y "fastpq_keccak_run4_avx512y" (skipSig (sideBySide 4) 8 4 3 5 136) (skipWant (sideBySide 4) 4 [0, 1] 5 136) after KeccakPermute4Avx512yFor4.pieces
keccak_routine case9 keccak_avx512y "fastpq_keccak_run4_avx512y" (skipSig (sideBySide 4) 8 4 3 5 168) (skipWant (sideBySide 4) 4 [0, 1] 5 168) after KeccakPermute4Avx512yFor4.pieces
theorem holds : Skips keccak_avx512y "fastpq_keccak_run4_avx512y" (sideBySide 4) 8 4 3 [0, 1] := Skips.of <| by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, and_assoc]
  exact ⟨case0.holds, case1.holds, case2.holds, case3.holds, case4.holds, case5.holds, case6.holds, case7.holds, case8.holds, case9.holds⟩
end PQ.Keccak.Run4Avx512ySkip3
