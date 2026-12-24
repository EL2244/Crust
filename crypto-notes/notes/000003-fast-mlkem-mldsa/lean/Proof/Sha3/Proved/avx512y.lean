import Proof.Sha3.Text.avx512y
import Proof.Top.Pools.avx512y
import Proof.Top.Stands.avx512y
namespace PQ
theorem sha3_avx512y : ∃ Is, Sha3.Proper Is ∧ Build.Proved ⟨false, Top.avx512yAsm, Text.avx512y⟩ fun _ : Perm => Sha3.api Is "avx512y" :=
  Sha3.proved Sha3.avx512y.checked (fun _ => Sha3.avx512y.plan.quiet) rfl (by decide) (by simp [Top.avx512yPool, Sha3.avx512y.pair]) (by simp [Top.avx512yPool, Sha3.avx512y.pair])
    (Top.avx512yPool_acts (by simp [Top.avx512yAsm]) ) Top.avx512y_stands
end PQ
