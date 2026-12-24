import Proof.Dsa.Backed.samplers_neon_neon
import Proof.Dsa.Backed.etas_neon_neon
import Proof.Dsa.Backed.challenges_neon_neon
import Proof.Dsa.Backed.rings_wide_neon
import Proof.Dsa.Backed.termed_neon_neon
import Proof.Dsa.Backed.apple.Sane
import Proof.Top.Pools.apple
import Proof.Top.Stands.apple
import Proof.Top.Wipes
namespace PQ.Dsa
theorem apple_backed : apple.Backed Top.appleAsm where
  own := (((((samplers_neon_neon (by simp [Top.appleAsm])).append (etas_neon_neon (by simp [Top.appleAsm]))).append (challenges_neon_neon (by simp [Top.appleAsm]))).append (rings_wide_neon (by simp [Top.appleAsm]))).append (termed_neon_neon (by simp [Top.appleAsm]))).append nofun
  pool := Top.applePool_acts (by simp [Top.appleAsm])
  wipe _ a b c := ⟨_, (by simp [Top.appleAsm]), Top.wipe_neon_has a b c⟩
  verify := readied_total (wide.verify_c44.means.acts.total (by decide +kernel))
  sane := apple_sane
end PQ.Dsa
