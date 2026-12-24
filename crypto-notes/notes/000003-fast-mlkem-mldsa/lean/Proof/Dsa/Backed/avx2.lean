import Proof.Dsa.Backed.samplers_avx2_8
import Proof.Dsa.Backed.etas_avx2_8
import Proof.Dsa.Backed.challenges_avx2_8
import Proof.Dsa.Backed.rings_avx2_8
import Proof.Dsa.Backed.termed_avx2_8
import Proof.Dsa.Backed.avx2.Sane
import Proof.Top.Pools.avx2
import Proof.Top.Stands.avx2
import Proof.Top.Wipes
namespace PQ.Dsa
theorem avx2_backed : avx2.Backed Top.avx2Asm where
  own := (((((samplers_avx2_8 (by simp [Top.avx2Asm])).append (etas_avx2_8 (by simp [Top.avx2Asm]))).append (challenges_avx2_8 (by simp [Top.avx2Asm]))).append (rings_avx2_8 (by simp [Top.avx2Asm]))).append (termed_avx2_8 (by simp [Top.avx2Asm]))).append nofun
  pool := Top.avx2Pool_acts (by simp [Top.avx2Asm])
  wipe _ a b c := ⟨_, (by simp [Top.avx2Asm]), Top.wipe_avx2_has a b c⟩
  verify := readied_total (avx2.verify_c44.means.acts.total (by decide +kernel))
  sane := avx2_sane
end PQ.Dsa
