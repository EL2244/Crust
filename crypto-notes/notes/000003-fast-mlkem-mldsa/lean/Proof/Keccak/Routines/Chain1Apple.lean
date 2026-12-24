import Proof.Keccak.Cert
import Proof.Keccak.Routines.FastpqKeccakRoundsAppleFor1
namespace PQ.Keccak.Chain1Apple
open PQ.Code
keccak_routine case0 keccak_apple "fastpq_keccak_chain1_apple" (chainSig (apple) 176 1 (apple.places 1) 1) (chainWant (apple) 1 (apple.places 1) 1) after FastpqKeccakRoundsAppleFor1.pieces
keccak_routine case1 keccak_apple "fastpq_keccak_chain1_apple" (chainSig (apple) 176 1 (apple.places 1) 2) (chainWant (apple) 1 (apple.places 1) 2) after FastpqKeccakRoundsAppleFor1.pieces
keccak_routine case2 keccak_apple "fastpq_keccak_chain1_apple" (chainSig (apple) 176 1 (apple.places 1) 3) (chainWant (apple) 1 (apple.places 1) 3) after FastpqKeccakRoundsAppleFor1.pieces
keccak_routine case3 keccak_apple "fastpq_keccak_chain1_apple" (chainSig (apple) 176 1 (apple.places 1) 4) (chainWant (apple) 1 (apple.places 1) 4) after FastpqKeccakRoundsAppleFor1.pieces
keccak_routine case4 keccak_apple "fastpq_keccak_chain1_apple" (chainSig (apple) 176 1 (apple.places 1) 5) (chainWant (apple) 1 (apple.places 1) 5) after FastpqKeccakRoundsAppleFor1.pieces
keccak_routine case5 keccak_apple "fastpq_keccak_chain1_apple" (chainSig (apple) 176 1 (apple.places 1) 6) (chainWant (apple) 1 (apple.places 1) 6) after FastpqKeccakRoundsAppleFor1.pieces
keccak_routine case6 keccak_apple "fastpq_keccak_chain1_apple" (chainSig (apple) 176 1 (apple.places 1) 7) (chainWant (apple) 1 (apple.places 1) 7) after FastpqKeccakRoundsAppleFor1.pieces
keccak_routine case7 keccak_apple "fastpq_keccak_chain1_apple" (chainSig (apple) 176 1 (apple.places 1) 8) (chainWant (apple) 1 (apple.places 1) 8) after FastpqKeccakRoundsAppleFor1.pieces
keccak_routine case8 keccak_apple "fastpq_keccak_chain1_apple" (chainSig (apple) 176 1 (apple.places 1) 9) (chainWant (apple) 1 (apple.places 1) 9) after FastpqKeccakRoundsAppleFor1.pieces
keccak_routine case9 keccak_apple "fastpq_keccak_chain1_apple" (chainSig (apple) 176 1 (apple.places 1) 10) (chainWant (apple) 1 (apple.places 1) 10) after FastpqKeccakRoundsAppleFor1.pieces
keccak_routine case10 keccak_apple "fastpq_keccak_chain1_apple" (chainSig (apple) 176 1 (apple.places 1) 11) (chainWant (apple) 1 (apple.places 1) 11) after FastpqKeccakRoundsAppleFor1.pieces
keccak_routine case11 keccak_apple "fastpq_keccak_chain1_apple" (chainSig (apple) 176 1 (apple.places 1) 12) (chainWant (apple) 1 (apple.places 1) 12) after FastpqKeccakRoundsAppleFor1.pieces
theorem holds : Chains keccak_apple "fastpq_keccak_chain1_apple" (apple) 176 1 (apple.places 1) := by
  simp only [Chains, counts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨restate case0.holds fun x => chain_eval x .., restate case1.holds fun x => chain_eval x .., restate case2.holds fun x => chain_eval x .., restate case3.holds fun x => chain_eval x .., restate case4.holds fun x => chain_eval x .., restate case5.holds fun x => chain_eval x .., restate case6.holds fun x => chain_eval x .., restate case7.holds fun x => chain_eval x .., restate case8.holds fun x => chain_eval x .., restate case9.holds fun x => chain_eval x .., restate case10.holds fun x => chain_eval x .., restate case11.holds fun x => chain_eval x ..⟩
end PQ.Keccak.Chain1Apple
