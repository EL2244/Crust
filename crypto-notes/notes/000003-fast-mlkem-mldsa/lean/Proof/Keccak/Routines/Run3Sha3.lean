import Proof.Keccak.Cert
import Proof.Code.KeccakSha3
namespace PQ.Keccak.Run3Sha3
open PQ.Code
keccak_loop loop0 keccak_sha3 "fastpq_keccak_run3_sha3" "Lfastpq_keccak_run3_sha3_second" "Lfastpq_keccak_run3_sha3_first" (runSig (sha3) 256 3 [] 1 136)
keccak_library pieces0 loop0 keccak_sha3 "fastpq_keccak_run3_sha3" (runSig (sha3) 256 3 [] 1 136) (runWant (sha3) 3 [] 1 136)
keccak_routine case0 keccak_sha3 "fastpq_keccak_run3_sha3" (runSig (sha3) 256 3 [] 1 136) (runWant (sha3) 3 [] 1 136) after pieces0
keccak_routine case1 keccak_sha3 "fastpq_keccak_run3_sha3" (runSig (sha3) 256 3 [] 1 168) (runWant (sha3) 3 [] 1 168) after pieces0
keccak_routine case2 keccak_sha3 "fastpq_keccak_run3_sha3" (runSig (sha3) 256 3 [] 2 136) (runWant (sha3) 3 [] 2 136) after pieces0
keccak_routine case3 keccak_sha3 "fastpq_keccak_run3_sha3" (runSig (sha3) 256 3 [] 2 168) (runWant (sha3) 3 [] 2 168) after pieces0
keccak_routine case4 keccak_sha3 "fastpq_keccak_run3_sha3" (runSig (sha3) 256 3 [] 3 136) (runWant (sha3) 3 [] 3 136) after pieces0
keccak_routine case5 keccak_sha3 "fastpq_keccak_run3_sha3" (runSig (sha3) 256 3 [] 3 168) (runWant (sha3) 3 [] 3 168) after pieces0
keccak_routine case6 keccak_sha3 "fastpq_keccak_run3_sha3" (runSig (sha3) 256 3 [] 4 136) (runWant (sha3) 3 [] 4 136) after pieces0
keccak_routine case7 keccak_sha3 "fastpq_keccak_run3_sha3" (runSig (sha3) 256 3 [] 4 168) (runWant (sha3) 3 [] 4 168) after pieces0
keccak_routine case8 keccak_sha3 "fastpq_keccak_run3_sha3" (runSig (sha3) 256 3 [] 5 136) (runWant (sha3) 3 [] 5 136) after pieces0
keccak_routine case9 keccak_sha3 "fastpq_keccak_run3_sha3" (runSig (sha3) 256 3 [] 5 168) (runWant (sha3) 3 [] 5 168) after pieces0
theorem holds : Runs keccak_sha3 "fastpq_keccak_run3_sha3" (sha3) 256 3 [] := by
  simp only [Runs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, and_assoc]
  exact ⟨restate case0.holds fun x => run_eval x .., restate case1.holds fun x => run_eval x .., restate case2.holds fun x => run_eval x .., restate case3.holds fun x => run_eval x .., restate case4.holds fun x => run_eval x .., restate case5.holds fun x => run_eval x .., restate case6.holds fun x => run_eval x .., restate case7.holds fun x => run_eval x .., restate case8.holds fun x => run_eval x .., restate case9.holds fun x => run_eval x ..⟩
end PQ.Keccak.Run3Sha3
