import Proof.Keccak.Cert
import Proof.Code.KeccakNeon
namespace PQ.Keccak.Run4Neon
open PQ.Code
keccak_loop loop0 keccak_neon "fastpq_keccak_run4_neon" "Lfastpq_keccak_run4_neon_first" "Lfastpq_keccak_run4_neon_first" (runSig (neon) 256 4 [] 1 136)
keccak_library pieces0 loop0 keccak_neon "fastpq_keccak_run4_neon" (runSig (neon) 256 4 [] 1 136) (runWant (neon) 4 [] 1 136)
keccak_loop loop1 keccak_neon "fastpq_keccak_run4_neon" "Lfastpq_keccak_run4_neon_first" "Lfastpq_keccak_run4_neon_first" (runSig (neon) 256 4 [] 1 136) after pieces0
keccak_library pieces1 loop1 keccak_neon "fastpq_keccak_run4_neon" (runSig (neon) 256 4 [] 1 136) (runWant (neon) 4 [] 1 136) after pieces0
keccak_routine case0 keccak_neon "fastpq_keccak_run4_neon" (runSig (neon) 256 4 [] 1 136) (runWant (neon) 4 [] 1 136) after pieces1
keccak_routine case1 keccak_neon "fastpq_keccak_run4_neon" (runSig (neon) 256 4 [] 1 168) (runWant (neon) 4 [] 1 168) after pieces1
keccak_routine case2 keccak_neon "fastpq_keccak_run4_neon" (runSig (neon) 256 4 [] 2 136) (runWant (neon) 4 [] 2 136) after pieces1
keccak_routine case3 keccak_neon "fastpq_keccak_run4_neon" (runSig (neon) 256 4 [] 2 168) (runWant (neon) 4 [] 2 168) after pieces1
keccak_routine case4 keccak_neon "fastpq_keccak_run4_neon" (runSig (neon) 256 4 [] 3 136) (runWant (neon) 4 [] 3 136) after pieces1
keccak_routine case5 keccak_neon "fastpq_keccak_run4_neon" (runSig (neon) 256 4 [] 3 168) (runWant (neon) 4 [] 3 168) after pieces1
keccak_routine case6 keccak_neon "fastpq_keccak_run4_neon" (runSig (neon) 256 4 [] 4 136) (runWant (neon) 4 [] 4 136) after pieces1
keccak_routine case7 keccak_neon "fastpq_keccak_run4_neon" (runSig (neon) 256 4 [] 4 168) (runWant (neon) 4 [] 4 168) after pieces1
keccak_routine case8 keccak_neon "fastpq_keccak_run4_neon" (runSig (neon) 256 4 [] 5 136) (runWant (neon) 4 [] 5 136) after pieces1
keccak_routine case9 keccak_neon "fastpq_keccak_run4_neon" (runSig (neon) 256 4 [] 5 168) (runWant (neon) 4 [] 5 168) after pieces1
theorem holds : Runs keccak_neon "fastpq_keccak_run4_neon" (neon) 256 4 [] := by
  simp only [Runs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, and_assoc]
  exact ⟨restate case0.holds fun x => run_eval x .., restate case1.holds fun x => run_eval x .., restate case2.holds fun x => run_eval x .., restate case3.holds fun x => run_eval x .., restate case4.holds fun x => run_eval x .., restate case5.holds fun x => run_eval x .., restate case6.holds fun x => run_eval x .., restate case7.holds fun x => run_eval x .., restate case8.holds fun x => run_eval x .., restate case9.holds fun x => run_eval x ..⟩
end PQ.Keccak.Run4Neon
