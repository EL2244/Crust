import Proof.Keccak.Cert
import Proof.Keccak.Routines.KeccakPermute1Avx512For1
namespace PQ.Keccak.Chain1Avx512
open PQ.Code
keccak_routine case0 keccak_avx512 "fastpq_keccak_chain1_avx512" (chainSig (sideBySide 8) 8 1 [] 1) (chainWant (sideBySide 8) 1 [] 1) after KeccakPermute1Avx512For1.pieces
keccak_routine case1 keccak_avx512 "fastpq_keccak_chain1_avx512" (chainSig (sideBySide 8) 8 1 [] 2) (chainWant (sideBySide 8) 1 [] 2) after KeccakPermute1Avx512For1.pieces
keccak_routine case2 keccak_avx512 "fastpq_keccak_chain1_avx512" (chainSig (sideBySide 8) 8 1 [] 3) (chainWant (sideBySide 8) 1 [] 3) after KeccakPermute1Avx512For1.pieces
keccak_routine case3 keccak_avx512 "fastpq_keccak_chain1_avx512" (chainSig (sideBySide 8) 8 1 [] 4) (chainWant (sideBySide 8) 1 [] 4) after KeccakPermute1Avx512For1.pieces
keccak_routine case4 keccak_avx512 "fastpq_keccak_chain1_avx512" (chainSig (sideBySide 8) 8 1 [] 5) (chainWant (sideBySide 8) 1 [] 5) after KeccakPermute1Avx512For1.pieces
keccak_routine case5 keccak_avx512 "fastpq_keccak_chain1_avx512" (chainSig (sideBySide 8) 8 1 [] 6) (chainWant (sideBySide 8) 1 [] 6) after KeccakPermute1Avx512For1.pieces
keccak_routine case6 keccak_avx512 "fastpq_keccak_chain1_avx512" (chainSig (sideBySide 8) 8 1 [] 7) (chainWant (sideBySide 8) 1 [] 7) after KeccakPermute1Avx512For1.pieces
keccak_routine case7 keccak_avx512 "fastpq_keccak_chain1_avx512" (chainSig (sideBySide 8) 8 1 [] 8) (chainWant (sideBySide 8) 1 [] 8) after KeccakPermute1Avx512For1.pieces
keccak_routine case8 keccak_avx512 "fastpq_keccak_chain1_avx512" (chainSig (sideBySide 8) 8 1 [] 9) (chainWant (sideBySide 8) 1 [] 9) after KeccakPermute1Avx512For1.pieces
keccak_routine case9 keccak_avx512 "fastpq_keccak_chain1_avx512" (chainSig (sideBySide 8) 8 1 [] 10) (chainWant (sideBySide 8) 1 [] 10) after KeccakPermute1Avx512For1.pieces
keccak_routine case10 keccak_avx512 "fastpq_keccak_chain1_avx512" (chainSig (sideBySide 8) 8 1 [] 11) (chainWant (sideBySide 8) 1 [] 11) after KeccakPermute1Avx512For1.pieces
keccak_routine case11 keccak_avx512 "fastpq_keccak_chain1_avx512" (chainSig (sideBySide 8) 8 1 [] 12) (chainWant (sideBySide 8) 1 [] 12) after KeccakPermute1Avx512For1.pieces
theorem holds : Chains keccak_avx512 "fastpq_keccak_chain1_avx512" (sideBySide 8) 8 1 [] := by
  simp only [Chains, counts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨restate case0.holds fun x => chain_eval x .., restate case1.holds fun x => chain_eval x .., restate case2.holds fun x => chain_eval x .., restate case3.holds fun x => chain_eval x .., restate case4.holds fun x => chain_eval x .., restate case5.holds fun x => chain_eval x .., restate case6.holds fun x => chain_eval x .., restate case7.holds fun x => chain_eval x .., restate case8.holds fun x => chain_eval x .., restate case9.holds fun x => chain_eval x .., restate case10.holds fun x => chain_eval x .., restate case11.holds fun x => chain_eval x ..⟩
end PQ.Keccak.Chain1Avx512
