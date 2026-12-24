import Proof.Dsa.Backed.samplers_avx512y_8
import Proof.Dsa.Backed.etas_avx2_8
import Proof.Dsa.Backed.challenges_avx512y_8
import Proof.Dsa.Backed.rings_avx512y_8
import Proof.Dsa.Backed.termed_avx512y_8
import Proof.Dsa.Backed.avx512y.Sane
import Proof.Top.Pools.avx512y
import Proof.Top.Stands.avx512y
import Proof.Top.Wipes
namespace PQ.Dsa
theorem avx512y_backed : avx512y.Backed Top.avx512yAsm where
  own := (((((samplers_avx512y_8 (by simp [Top.avx512yAsm])).append (etas_avx2_8 (by simp [Top.avx512yAsm]))).append (challenges_avx512y_8 (by simp [Top.avx512yAsm]))).append (rings_avx512y_8 (by simp [Top.avx512yAsm]))).append (termed_avx512y_8 (by simp [Top.avx512yAsm]))).append nofun
  pool := Top.avx512yPool_acts (by simp [Top.avx512yAsm])
  wipe _ a b c := ⟨_, (by simp [Top.avx512yAsm]), Top.wipe_avx2_has a b c⟩
  verify := readied_total (avx512y.verify_c44.means.acts.total (by decide +kernel))
  sane := avx512y_sane
end PQ.Dsa
