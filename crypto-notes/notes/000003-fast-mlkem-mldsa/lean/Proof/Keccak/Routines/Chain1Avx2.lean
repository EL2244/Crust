import Proof.Keccak.Cert
import Proof.Keccak.Routines.KeccakPermute1Avx2For1
namespace PQ.Keccak.Chain1Avx2
open PQ.Code
keccak_routine case0 keccak_avx2 "fastpq_keccak_chain1_avx2" (chainSig withSpare 56 1 (List.range' 100 25) 1) (chainWant withSpare 1 (List.range' 100 25) 1) after KeccakPermute1Avx2For1.pieces
keccak_routine case1 keccak_avx2 "fastpq_keccak_chain1_avx2" (chainSig withSpare 56 1 (List.range' 100 25) 2) (chainWant withSpare 1 (List.range' 100 25) 2) after KeccakPermute1Avx2For1.pieces
keccak_routine case2 keccak_avx2 "fastpq_keccak_chain1_avx2" (chainSig withSpare 56 1 (List.range' 100 25) 3) (chainWant withSpare 1 (List.range' 100 25) 3) after KeccakPermute1Avx2For1.pieces
keccak_routine case3 keccak_avx2 "fastpq_keccak_chain1_avx2" (chainSig withSpare 56 1 (List.range' 100 25) 4) (chainWant withSpare 1 (List.range' 100 25) 4) after KeccakPermute1Avx2For1.pieces
keccak_routine case4 keccak_avx2 "fastpq_keccak_chain1_avx2" (chainSig withSpare 56 1 (List.range' 100 25) 5) (chainWant withSpare 1 (List.range' 100 25) 5) after KeccakPermute1Avx2For1.pieces
keccak_routine case5 keccak_avx2 "fastpq_keccak_chain1_avx2" (chainSig withSpare 56 1 (List.range' 100 25) 6) (chainWant withSpare 1 (List.range' 100 25) 6) after KeccakPermute1Avx2For1.pieces
keccak_routine case6 keccak_avx2 "fastpq_keccak_chain1_avx2" (chainSig withSpare 56 1 (List.range' 100 25) 7) (chainWant withSpare 1 (List.range' 100 25) 7) after KeccakPermute1Avx2For1.pieces
keccak_routine case7 keccak_avx2 "fastpq_keccak_chain1_avx2" (chainSig withSpare 56 1 (List.range' 100 25) 8) (chainWant withSpare 1 (List.range' 100 25) 8) after KeccakPermute1Avx2For1.pieces
keccak_routine case8 keccak_avx2 "fastpq_keccak_chain1_avx2" (chainSig withSpare 56 1 (List.range' 100 25) 9) (chainWant withSpare 1 (List.range' 100 25) 9) after KeccakPermute1Avx2For1.pieces
keccak_routine case9 keccak_avx2 "fastpq_keccak_chain1_avx2" (chainSig withSpare 56 1 (List.range' 100 25) 10) (chainWant withSpare 1 (List.range' 100 25) 10) after KeccakPermute1Avx2For1.pieces
keccak_routine case10 keccak_avx2 "fastpq_keccak_chain1_avx2" (chainSig withSpare 56 1 (List.range' 100 25) 11) (chainWant withSpare 1 (List.range' 100 25) 11) after KeccakPermute1Avx2For1.pieces
keccak_routine case11 keccak_avx2 "fastpq_keccak_chain1_avx2" (chainSig withSpare 56 1 (List.range' 100 25) 12) (chainWant withSpare 1 (List.range' 100 25) 12) after KeccakPermute1Avx2For1.pieces
theorem holds : Chains keccak_avx2 "fastpq_keccak_chain1_avx2" withSpare 56 1 (List.range' 100 25) := by
  simp only [Chains, counts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨restate case0.holds fun x => chain_eval x .., restate case1.holds fun x => chain_eval x .., restate case2.holds fun x => chain_eval x .., restate case3.holds fun x => chain_eval x .., restate case4.holds fun x => chain_eval x .., restate case5.holds fun x => chain_eval x .., restate case6.holds fun x => chain_eval x .., restate case7.holds fun x => chain_eval x .., restate case8.holds fun x => chain_eval x .., restate case9.holds fun x => chain_eval x .., restate case10.holds fun x => chain_eval x .., restate case11.holds fun x => chain_eval x ..⟩
end PQ.Keccak.Chain1Avx2
