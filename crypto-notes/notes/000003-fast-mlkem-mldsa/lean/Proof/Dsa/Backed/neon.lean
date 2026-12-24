import Proof.Dsa.Backed.samplers_neon_neon
import Proof.Dsa.Backed.etas_neon_neon
import Proof.Dsa.Backed.challenges_neon_neon
import Proof.Dsa.Backed.rings_neon_neon
import Proof.Dsa.Backed.termed_neon_neon
import Proof.Dsa.Backed.woven_neon_neon
import Proof.Dsa.Backed.neon.Sane
import Proof.Top.Pools.neon
import Proof.Top.Stands.neon
import Proof.Top.Wipes
namespace PQ.Dsa
theorem neon_backed : neonB.Backed Top.neonAsm where
  own := (((((samplers_neon_neon (by simp [Top.neonAsm])).append (etas_neon_neon (by simp [Top.neonAsm]))).append (challenges_neon_neon (by simp [Top.neonAsm]))).append (rings_neon_neon (by simp [Top.neonAsm]))).append (termed_neon_neon (by simp [Top.neonAsm]))).append (woven_neon_neon (by simp [Top.neonAsm]))
  pool := Top.neonPool_acts (by simp [Top.neonAsm])
  wipe _ a b c := ⟨_, (by simp [Top.neonAsm]), Top.wipe_neon_has a b c⟩
  verify := readied_total (neon.verify_c44.means.acts.total (by decide +kernel))
  sane := neon_sane
end PQ.Dsa
