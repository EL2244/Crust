import Proof.Sha3.Text.v2
import Proof.Top.Pools.v2
import Proof.Top.Stands.v2
namespace PQ
theorem sha3_v2 : ∃ Is, Sha3.Proper Is ∧ Build.Proved ⟨true, Top.v2Asm, Text.v2⟩ fun _ : Perm => Sha3.api Is "v2" :=
  Sha3.proved Sha3.v2.checked (fun _ => Sha3.v2.plan.quiet) rfl (by decide) (by simp [Top.v2Pool, Sha3.v2.pair]) (by simp [Top.v2Pool, Sha3.v2.pair])
    (Top.v2Pool_acts (by simp [Top.v2Asm]) ) Top.v2_stands
end PQ
