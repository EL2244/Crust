import Proof.Sha3.Text.apple
import Proof.Top.Pools.apple
import Proof.Top.Stands.apple
namespace PQ
theorem sha3_apple : ∃ Is, Sha3.Proper Is ∧ Build.Proved ⟨true, Top.appleAsm, Text.apple⟩ fun _ : Perm => Sha3.api Is "apple" :=
  Sha3.proved Sha3.apple.checked (fun _ => Sha3.apple.plan.quiet) rfl (by decide) (by simp [Top.applePool, Sha3.apple.pair]) (by simp [Top.applePool, Sha3.apple.pair])
    (Top.applePool_acts (by simp [Top.appleAsm]) ) Top.apple_stands
end PQ
