import Proof.Keccak.Cert
import Proof.Code.KeccakNeon
namespace PQ.Keccak.One168Neon
open PQ.Code
keccak_loop loop0 keccak_neon "fastpq_keccak_one168_neon" "Lfastpq_keccak_absorb_neon_first" "Lfastpq_keccak_absorb_neon_first" (oneSig true 192 21 1)
keccak_library pieces0 loop0 keccak_neon "fastpq_keccak_one168_neon" (oneSig true 192 21 1) (oneWant true 21 1)
keccak_routine case0 keccak_neon "fastpq_keccak_one168_neon" (oneSig true 192 21 1) (oneWant true 21 1) after pieces0
keccak_routine case1 keccak_neon "fastpq_keccak_one168_neon" (oneSig true 192 21 2) (oneWant true 21 2) after pieces0
keccak_routine case2 keccak_neon "fastpq_keccak_one168_neon" (oneSig true 192 21 3) (oneWant true 21 3) after pieces0
keccak_routine case3 keccak_neon "fastpq_keccak_one168_neon" (oneSig true 192 21 4) (oneWant true 21 4) after pieces0
keccak_routine case4 keccak_neon "fastpq_keccak_one168_neon" (oneSig true 192 21 5) (oneWant true 21 5) after pieces0
keccak_routine case5 keccak_neon "fastpq_keccak_one168_neon" (oneSig true 192 21 6) (oneWant true 21 6) after pieces0
keccak_routine case6 keccak_neon "fastpq_keccak_one168_neon" (oneSig true 192 21 7) (oneWant true 21 7) after pieces0
keccak_routine case7 keccak_neon "fastpq_keccak_one168_neon" (oneSig true 192 21 8) (oneWant true 21 8) after pieces0
keccak_routine case8 keccak_neon "fastpq_keccak_one168_neon" (oneSig true 192 21 9) (oneWant true 21 9) after pieces0
keccak_routine case9 keccak_neon "fastpq_keccak_one168_neon" (oneSig true 192 21 10) (oneWant true 21 10) after pieces0
keccak_routine case10 keccak_neon "fastpq_keccak_one168_neon" (oneSig true 192 21 11) (oneWant true 21 11) after pieces0
keccak_routine case11 keccak_neon "fastpq_keccak_one168_neon" (oneSig true 192 21 12) (oneWant true 21 12) after pieces0
theorem holds : Absorbs keccak_neon "fastpq_keccak_one168_neon" true 192 21 := by
  simp only [Absorbs, counts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨restate case0.holds fun x => one_eval x .., restate case1.holds fun x => one_eval x .., restate case2.holds fun x => one_eval x .., restate case3.holds fun x => one_eval x .., restate case4.holds fun x => one_eval x .., restate case5.holds fun x => one_eval x .., restate case6.holds fun x => one_eval x .., restate case7.holds fun x => one_eval x .., restate case8.holds fun x => one_eval x .., restate case9.holds fun x => one_eval x .., restate case10.holds fun x => one_eval x .., restate case11.holds fun x => one_eval x ..⟩
end PQ.Keccak.One168Neon
