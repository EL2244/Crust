import Proof.Sha3.Text.neon
import Proof.Top.Pools.neon
import Proof.Top.Stands.neon
namespace PQ
theorem sha3_neon : ∃ Is, Sha3.Proper Is ∧ Build.Proved ⟨true, Top.neonAsm, Text.neon⟩ fun _ : Perm => Sha3.api Is "neon" :=
  Sha3.proved Sha3.neon.checked (fun _ => Sha3.neon.plan.quiet) rfl (by decide) (by simp [Top.neonPool, Sha3.neon.pair]) (by simp [Top.neonPool, Sha3.neon.pair])
    (Top.neonPool_acts (by simp [Top.neonAsm]) ) Top.neon_stands
end PQ
