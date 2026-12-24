import Proof.Keccak.Cert
import Proof.Keccak.Routines.FastpqKeccakRoundsAppleFor1
namespace PQ.Keccak.One136Apple
open PQ.Code
keccak_routine case0 keccak_apple "fastpq_keccak_one136_apple" (oneSig true 176 17 1) (oneWant true 17 1) after FastpqKeccakRoundsAppleFor1.pieces
keccak_routine case1 keccak_apple "fastpq_keccak_one136_apple" (oneSig true 176 17 2) (oneWant true 17 2) after FastpqKeccakRoundsAppleFor1.pieces
keccak_routine case2 keccak_apple "fastpq_keccak_one136_apple" (oneSig true 176 17 3) (oneWant true 17 3) after FastpqKeccakRoundsAppleFor1.pieces
keccak_routine case3 keccak_apple "fastpq_keccak_one136_apple" (oneSig true 176 17 4) (oneWant true 17 4) after FastpqKeccakRoundsAppleFor1.pieces
keccak_routine case4 keccak_apple "fastpq_keccak_one136_apple" (oneSig true 176 17 5) (oneWant true 17 5) after FastpqKeccakRoundsAppleFor1.pieces
keccak_routine case5 keccak_apple "fastpq_keccak_one136_apple" (oneSig true 176 17 6) (oneWant true 17 6) after FastpqKeccakRoundsAppleFor1.pieces
keccak_routine case6 keccak_apple "fastpq_keccak_one136_apple" (oneSig true 176 17 7) (oneWant true 17 7) after FastpqKeccakRoundsAppleFor1.pieces
keccak_routine case7 keccak_apple "fastpq_keccak_one136_apple" (oneSig true 176 17 8) (oneWant true 17 8) after FastpqKeccakRoundsAppleFor1.pieces
keccak_routine case8 keccak_apple "fastpq_keccak_one136_apple" (oneSig true 176 17 9) (oneWant true 17 9) after FastpqKeccakRoundsAppleFor1.pieces
keccak_routine case9 keccak_apple "fastpq_keccak_one136_apple" (oneSig true 176 17 10) (oneWant true 17 10) after FastpqKeccakRoundsAppleFor1.pieces
keccak_routine case10 keccak_apple "fastpq_keccak_one136_apple" (oneSig true 176 17 11) (oneWant true 17 11) after FastpqKeccakRoundsAppleFor1.pieces
keccak_routine case11 keccak_apple "fastpq_keccak_one136_apple" (oneSig true 176 17 12) (oneWant true 17 12) after FastpqKeccakRoundsAppleFor1.pieces
theorem holds : Absorbs keccak_apple "fastpq_keccak_one136_apple" true 176 17 := by
  simp only [Absorbs, counts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨restate case0.holds fun x => one_eval x .., restate case1.holds fun x => one_eval x .., restate case2.holds fun x => one_eval x .., restate case3.holds fun x => one_eval x .., restate case4.holds fun x => one_eval x .., restate case5.holds fun x => one_eval x .., restate case6.holds fun x => one_eval x .., restate case7.holds fun x => one_eval x .., restate case8.holds fun x => one_eval x .., restate case9.holds fun x => one_eval x .., restate case10.holds fun x => one_eval x .., restate case11.holds fun x => one_eval x ..⟩
end PQ.Keccak.One136Apple
