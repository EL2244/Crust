import Proof.Dsa.Backed.samplers_neon_neon
import Proof.Dsa.Backed.etas_neon_neon
import Proof.Dsa.Backed.challenges_neon_neon
import Proof.Dsa.Backed.rings_wide_neon
import Proof.Dsa.Backed.termed_neon_neon
import Proof.Dsa.Backed.v2.Sane
import Proof.Top.Pools.v2
import Proof.Top.Stands.v2
import Proof.Top.Wipes
namespace PQ.Dsa
theorem v2_backed : v2.Backed Top.v2Asm where
  own := (((((samplers_neon_neon (by simp [Top.v2Asm])).append (etas_neon_neon (by simp [Top.v2Asm]))).append (challenges_neon_neon (by simp [Top.v2Asm]))).append (rings_wide_neon (by simp [Top.v2Asm]))).append (termed_neon_neon (by simp [Top.v2Asm]))).append nofun
  pool := Top.v2Pool_acts (by simp [Top.v2Asm])
  wipe _ a b c := ⟨_, (by simp [Top.v2Asm]), Top.wipe_neon_has a b c⟩
  verify := readied_total (wide.verify_c44.means.acts.total (by decide +kernel))
  sane := v2_sane
end PQ.Dsa
