import Proof.Keccak.Cert
import Proof.Keccak.Routines.FastpqKeccakRoundsAppleFor2
namespace PQ.Keccak.Run2Apple
open PQ.Code
keccak_routine case0 keccak_apple "fastpq_keccak_run2_apple" (runSig (apple) 176 2 [] 1 136) (runWant (apple) 2 [] 1 136) after FastpqKeccakRoundsAppleFor2.pieces
keccak_routine case1 keccak_apple "fastpq_keccak_run2_apple" (runSig (apple) 176 2 [] 1 168) (runWant (apple) 2 [] 1 168) after FastpqKeccakRoundsAppleFor2.pieces
keccak_routine case2 keccak_apple "fastpq_keccak_run2_apple" (runSig (apple) 176 2 [] 2 136) (runWant (apple) 2 [] 2 136) after FastpqKeccakRoundsAppleFor2.pieces
keccak_routine case3 keccak_apple "fastpq_keccak_run2_apple" (runSig (apple) 176 2 [] 2 168) (runWant (apple) 2 [] 2 168) after FastpqKeccakRoundsAppleFor2.pieces
keccak_routine case4 keccak_apple "fastpq_keccak_run2_apple" (runSig (apple) 176 2 [] 3 136) (runWant (apple) 2 [] 3 136) after FastpqKeccakRoundsAppleFor2.pieces
keccak_routine case5 keccak_apple "fastpq_keccak_run2_apple" (runSig (apple) 176 2 [] 3 168) (runWant (apple) 2 [] 3 168) after FastpqKeccakRoundsAppleFor2.pieces
keccak_routine case6 keccak_apple "fastpq_keccak_run2_apple" (runSig (apple) 176 2 [] 4 136) (runWant (apple) 2 [] 4 136) after FastpqKeccakRoundsAppleFor2.pieces
keccak_routine case7 keccak_apple "fastpq_keccak_run2_apple" (runSig (apple) 176 2 [] 4 168) (runWant (apple) 2 [] 4 168) after FastpqKeccakRoundsAppleFor2.pieces
keccak_routine case8 keccak_apple "fastpq_keccak_run2_apple" (runSig (apple) 176 2 [] 5 136) (runWant (apple) 2 [] 5 136) after FastpqKeccakRoundsAppleFor2.pieces
keccak_routine case9 keccak_apple "fastpq_keccak_run2_apple" (runSig (apple) 176 2 [] 5 168) (runWant (apple) 2 [] 5 168) after FastpqKeccakRoundsAppleFor2.pieces
theorem holds : Runs keccak_apple "fastpq_keccak_run2_apple" (apple) 176 2 [] := by
  simp only [Runs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, and_assoc]
  exact ⟨restate case0.holds fun x => run_eval x .., restate case1.holds fun x => run_eval x .., restate case2.holds fun x => run_eval x .., restate case3.holds fun x => run_eval x .., restate case4.holds fun x => run_eval x .., restate case5.holds fun x => run_eval x .., restate case6.holds fun x => run_eval x .., restate case7.holds fun x => run_eval x .., restate case8.holds fun x => run_eval x .., restate case9.holds fun x => run_eval x ..⟩
end PQ.Keccak.Run2Apple
