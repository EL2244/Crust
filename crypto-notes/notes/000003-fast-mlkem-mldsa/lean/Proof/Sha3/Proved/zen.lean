import Proof.Sha3.Text.zen
import Proof.Top.Pools.zen
import Proof.Top.Stands.zen
namespace PQ
theorem sha3_zen : ∃ Is, Sha3.Proper Is ∧ Build.Proved ⟨false, Top.zenAsm, Text.zen⟩ fun _ : Perm => Sha3.api Is "zen" :=
  Sha3.proved Sha3.zen.checked (fun _ => Sha3.zen.plan.quiet) rfl (by decide) (by simp [Top.zenPool, Sha3.zen.pair]) (by simp [Top.zenPool, Sha3.zen.pair])
    (Top.zenPool_acts (by simp [Top.zenAsm]) (by simp [Top.zenAsm]) ) Top.zen_stands
end PQ
