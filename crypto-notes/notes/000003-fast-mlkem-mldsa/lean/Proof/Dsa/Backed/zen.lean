import Proof.Dsa.Backed.samplers_avx512_16
import Proof.Dsa.Backed.etas_avx512_16
import Proof.Dsa.Backed.challenges_avx512y_16
import Proof.Dsa.Backed.rings_avx512_16
import Proof.Dsa.Backed.termed_avx512_16
import Proof.Dsa.Backed.zen.Sane
import Proof.Top.Pools.zen
import Proof.Top.Stands.zen
import Proof.Top.Wipes
namespace PQ.Dsa
theorem zen_backed : zen.Backed Top.zenAsm where
  own := (((((samplers_avx512_16 (by simp [Top.zenAsm])).append (etas_avx512_16 (by simp [Top.zenAsm]))).append (challenges_avx512y_16 (by simp [Top.zenAsm]))).append (rings_avx512_16 (by simp [Top.zenAsm]))).append (termed_avx512_16 (by simp [Top.zenAsm]))).append nofun
  pool := Top.zenPool_acts (by simp [Top.zenAsm]) (by simp [Top.zenAsm])
  wipe _ a b c := ⟨_, (by simp [Top.zenAsm]), Top.wipe_avx512_has a b c⟩
  verify := readied_total (avx512.verify_c44.means.acts.total (by decide +kernel))
  sane := zen_sane
end PQ.Dsa
