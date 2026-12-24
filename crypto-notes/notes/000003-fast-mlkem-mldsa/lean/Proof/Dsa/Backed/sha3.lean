import Proof.Dsa.Backed.samplers_neon_neon
import Proof.Dsa.Backed.etas_neon_neon
import Proof.Dsa.Backed.challenges_neon_neon
import Proof.Dsa.Backed.rings_wide_neon
import Proof.Dsa.Backed.termed_neon_neon
import Proof.Dsa.Backed.sha3.Sane
import Proof.Top.Pools.sha3
import Proof.Top.Stands.sha3
import Proof.Top.Wipes
namespace PQ.Dsa
theorem sha3_backed : sha3.Backed Top.sha3Asm where
  own := (((((samplers_neon_neon (by simp [Top.sha3Asm])).append (etas_neon_neon (by simp [Top.sha3Asm]))).append (challenges_neon_neon (by simp [Top.sha3Asm]))).append (rings_wide_neon (by simp [Top.sha3Asm]))).append (termed_neon_neon (by simp [Top.sha3Asm]))).append nofun
  pool := Top.sha3Pool_acts (by simp [Top.sha3Asm])
  wipe _ a b c := ⟨_, (by simp [Top.sha3Asm]), Top.wipe_neon_has a b c⟩
  verify := readied_total (wide.verify_c44.means.acts.total (by decide +kernel))
  sane := sha3_sane
end PQ.Dsa
