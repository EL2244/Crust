import Proof.Keccak.Cert
import Proof.Keccak.Routines.KeccakPermute4Avx512yFor1
namespace PQ.Keccak.One168Avx512y
open PQ.Code
keccak_routine case0 keccak_avx512y "fastpq_keccak_one168_avx512y" (oneSig false 8 21 1) (oneWant false 21 1) after KeccakPermute4Avx512yFor1.pieces
keccak_routine case1 keccak_avx512y "fastpq_keccak_one168_avx512y" (oneSig false 8 21 2) (oneWant false 21 2) after KeccakPermute4Avx512yFor1.pieces
keccak_routine case2 keccak_avx512y "fastpq_keccak_one168_avx512y" (oneSig false 8 21 3) (oneWant false 21 3) after KeccakPermute4Avx512yFor1.pieces
keccak_routine case3 keccak_avx512y "fastpq_keccak_one168_avx512y" (oneSig false 8 21 4) (oneWant false 21 4) after KeccakPermute4Avx512yFor1.pieces
keccak_routine case4 keccak_avx512y "fastpq_keccak_one168_avx512y" (oneSig false 8 21 5) (oneWant false 21 5) after KeccakPermute4Avx512yFor1.pieces
keccak_routine case5 keccak_avx512y "fastpq_keccak_one168_avx512y" (oneSig false 8 21 6) (oneWant false 21 6) after KeccakPermute4Avx512yFor1.pieces
keccak_routine case6 keccak_avx512y "fastpq_keccak_one168_avx512y" (oneSig false 8 21 7) (oneWant false 21 7) after KeccakPermute4Avx512yFor1.pieces
keccak_routine case7 keccak_avx512y "fastpq_keccak_one168_avx512y" (oneSig false 8 21 8) (oneWant false 21 8) after KeccakPermute4Avx512yFor1.pieces
keccak_routine case8 keccak_avx512y "fastpq_keccak_one168_avx512y" (oneSig false 8 21 9) (oneWant false 21 9) after KeccakPermute4Avx512yFor1.pieces
keccak_routine case9 keccak_avx512y "fastpq_keccak_one168_avx512y" (oneSig false 8 21 10) (oneWant false 21 10) after KeccakPermute4Avx512yFor1.pieces
keccak_routine case10 keccak_avx512y "fastpq_keccak_one168_avx512y" (oneSig false 8 21 11) (oneWant false 21 11) after KeccakPermute4Avx512yFor1.pieces
keccak_routine case11 keccak_avx512y "fastpq_keccak_one168_avx512y" (oneSig false 8 21 12) (oneWant false 21 12) after KeccakPermute4Avx512yFor1.pieces
theorem holds : Absorbs keccak_avx512y "fastpq_keccak_one168_avx512y" false 8 21 := by
  simp only [Absorbs, counts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨restate case0.holds fun x => one_eval x .., restate case1.holds fun x => one_eval x .., restate case2.holds fun x => one_eval x .., restate case3.holds fun x => one_eval x .., restate case4.holds fun x => one_eval x .., restate case5.holds fun x => one_eval x .., restate case6.holds fun x => one_eval x .., restate case7.holds fun x => one_eval x .., restate case8.holds fun x => one_eval x .., restate case9.holds fun x => one_eval x .., restate case10.holds fun x => one_eval x .., restate case11.holds fun x => one_eval x ..⟩
end PQ.Keccak.One168Avx512y
