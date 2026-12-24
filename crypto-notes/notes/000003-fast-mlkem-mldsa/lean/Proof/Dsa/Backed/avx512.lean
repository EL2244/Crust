import Proof.Dsa.Backed.samplers_avx512_16
import Proof.Dsa.Backed.etas_avx512_16
import Proof.Dsa.Backed.challenges_avx512y_16
import Proof.Dsa.Backed.rings_avx512_16
import Proof.Dsa.Backed.termed_avx512_16
import Proof.Dsa.Backed.avx512.Sane
import Proof.Top.Pools.avx512
import Proof.Top.Stands.avx512
import Proof.Top.Wipes
namespace PQ.Dsa
theorem avx512_backed : avx512.Backed Top.avx512Asm where
  own := (((((samplers_avx512_16 (by simp [Top.avx512Asm])).append (etas_avx512_16 (by simp [Top.avx512Asm]))).append (challenges_avx512y_16 (by simp [Top.avx512Asm]))).append (rings_avx512_16 (by simp [Top.avx512Asm]))).append (termed_avx512_16 (by simp [Top.avx512Asm]))).append nofun
  pool := Top.avx512Pool_acts (by simp [Top.avx512Asm])
  wipe _ a b c := ⟨_, (by simp [Top.avx512Asm]), Top.wipe_avx512_has a b c⟩
  verify := readied_total (avx512.verify_c44.means.acts.total (by decide +kernel))
  sane := avx512_sane
end PQ.Dsa
