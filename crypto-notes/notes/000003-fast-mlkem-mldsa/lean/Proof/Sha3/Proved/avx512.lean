import Proof.Sha3.Text.avx512
import Proof.Top.Pools.avx512
import Proof.Top.Stands.avx512
namespace PQ
theorem sha3_avx512 : ∃ Is, Sha3.Proper Is ∧ Build.Proved ⟨false, Top.avx512Asm, Text.avx512⟩ fun _ : Perm => Sha3.api Is "avx512" :=
  Sha3.proved Sha3.avx512.checked (fun _ => Sha3.avx512.plan.quiet) rfl (by decide) (by simp [Top.avx512Pool, Sha3.avx512.pair]) (by simp [Top.avx512Pool, Sha3.avx512.pair])
    (Top.avx512Pool_acts (by simp [Top.avx512Asm]) ) Top.avx512_stands
end PQ
