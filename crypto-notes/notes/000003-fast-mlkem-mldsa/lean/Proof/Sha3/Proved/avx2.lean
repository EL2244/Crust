import Proof.Sha3.Text.avx2
import Proof.Top.Pools.avx2
import Proof.Top.Stands.avx2
namespace PQ
theorem sha3_avx2 : ∃ Is, Sha3.Proper Is ∧ Build.Proved ⟨false, Top.avx2Asm, Text.avx2⟩ fun _ : Perm => Sha3.api Is "avx2" :=
  Sha3.proved Sha3.avx2.checked (fun _ => Sha3.avx2.plan.quiet) rfl (by decide) (by simp [Top.avx2Pool, Sha3.avx2.pair]) (by simp [Top.avx2Pool, Sha3.avx2.pair])
    (Top.avx2Pool_acts (by simp [Top.avx2Asm]) ) Top.avx2_stands
end PQ
