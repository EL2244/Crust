import Proof.Sha3.Text.sha3
import Proof.Top.Pools.sha3
import Proof.Top.Stands.sha3
namespace PQ
theorem sha3_sha3 : ∃ Is, Sha3.Proper Is ∧ Build.Proved ⟨true, Top.sha3Asm, Text.sha3⟩ fun _ : Perm => Sha3.api Is "sha3" :=
  Sha3.proved Sha3.sha3.checked (fun _ => Sha3.sha3.plan.quiet) rfl (by decide) (by simp [Top.sha3Pool, Sha3.sha3.pair]) (by simp [Top.sha3Pool, Sha3.sha3.pair])
    (Top.sha3Pool_acts (by simp [Top.sha3Asm]) ) Top.sha3_stands
end PQ
