import Proof.Keccak.Cert
import Proof.Keccak.Routines.KeccakPermute4Avx512yFor1
namespace PQ.Keccak.Run1Avx512y
open PQ.Code
keccak_routine case0 keccak_avx512y "fastpq_keccak_run1_avx512y" (runSig (sideBySide 4) 8 1 [] 1 136) (runWant (sideBySide 4) 1 [] 1 136) after KeccakPermute4Avx512yFor1.pieces
keccak_routine case1 keccak_avx512y "fastpq_keccak_run1_avx512y" (runSig (sideBySide 4) 8 1 [] 1 168) (runWant (sideBySide 4) 1 [] 1 168) after KeccakPermute4Avx512yFor1.pieces
keccak_routine case2 keccak_avx512y "fastpq_keccak_run1_avx512y" (runSig (sideBySide 4) 8 1 [] 2 136) (runWant (sideBySide 4) 1 [] 2 136) after KeccakPermute4Avx512yFor1.pieces
keccak_routine case3 keccak_avx512y "fastpq_keccak_run1_avx512y" (runSig (sideBySide 4) 8 1 [] 2 168) (runWant (sideBySide 4) 1 [] 2 168) after KeccakPermute4Avx512yFor1.pieces
keccak_routine case4 keccak_avx512y "fastpq_keccak_run1_avx512y" (runSig (sideBySide 4) 8 1 [] 3 136) (runWant (sideBySide 4) 1 [] 3 136) after KeccakPermute4Avx512yFor1.pieces
keccak_routine case5 keccak_avx512y "fastpq_keccak_run1_avx512y" (runSig (sideBySide 4) 8 1 [] 3 168) (runWant (sideBySide 4) 1 [] 3 168) after KeccakPermute4Avx512yFor1.pieces
keccak_routine case6 keccak_avx512y "fastpq_keccak_run1_avx512y" (runSig (sideBySide 4) 8 1 [] 4 136) (runWant (sideBySide 4) 1 [] 4 136) after KeccakPermute4Avx512yFor1.pieces
keccak_routine case7 keccak_avx512y "fastpq_keccak_run1_avx512y" (runSig (sideBySide 4) 8 1 [] 4 168) (runWant (sideBySide 4) 1 [] 4 168) after KeccakPermute4Avx512yFor1.pieces
keccak_routine case8 keccak_avx512y "fastpq_keccak_run1_avx512y" (runSig (sideBySide 4) 8 1 [] 5 136) (runWant (sideBySide 4) 1 [] 5 136) after KeccakPermute4Avx512yFor1.pieces
keccak_routine case9 keccak_avx512y "fastpq_keccak_run1_avx512y" (runSig (sideBySide 4) 8 1 [] 5 168) (runWant (sideBySide 4) 1 [] 5 168) after KeccakPermute4Avx512yFor1.pieces
theorem holds : Runs keccak_avx512y "fastpq_keccak_run1_avx512y" (sideBySide 4) 8 1 [] := by
  simp only [Runs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, and_assoc]
  exact ⟨restate case0.holds fun x => run_eval x .., restate case1.holds fun x => run_eval x .., restate case2.holds fun x => run_eval x .., restate case3.holds fun x => run_eval x .., restate case4.holds fun x => run_eval x .., restate case5.holds fun x => run_eval x .., restate case6.holds fun x => run_eval x .., restate case7.holds fun x => run_eval x .., restate case8.holds fun x => run_eval x .., restate case9.holds fun x => run_eval x ..⟩
end PQ.Keccak.Run1Avx512y
