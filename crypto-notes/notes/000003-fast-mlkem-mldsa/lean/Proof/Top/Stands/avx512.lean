import Proof.Code.kem_avx512
import Proof.Code.dsa_avx512
import Proof.Code.dsa_avx2
import Proof.Code.dsa_avx512y
import Proof.Code.EdgeX86
import Proof.Code.KeccakAvx512
import Proof.Dsa.avx512.aim44
import Proof.Dsa.avx512.hint_c44
import Proof.Dsa.avx512.verify_c44
import Proof.Dsa.avx512.aim65
import Proof.Dsa.avx512.hint_c65
import Proof.Dsa.avx512.verify_c65
import Proof.Dsa.avx512.aim87
import Proof.Dsa.avx512.hint_c87
import Proof.Dsa.avx512.verify_c87
import Proof.Edge.Copy
import Proof.Top.Called
import Gen.Asm.avx512
import Proof.Text.avx512
namespace PQ.Top
open PQ.Code
c_called avx512Calls Text.avx512
theorem avx512Calls.eq : among ("" :: avx512Calls.known) = [("fastpq_edge_copy_avx2", .copy false), ("fastpq_dsa_aim44_avx512", .aim 39), ("fastpq_dsa_hint_c44_avx512", .hintC 39), ("fastpq_dsa_verify_c44_avx512", .verifyC), ("fastpq_dsa_aim65_avx512", .aim 49), ("fastpq_dsa_hint_c65_avx512", .hintC 49), ("fastpq_dsa_verify_c65_avx512", .verifyC), ("fastpq_dsa_aim87_avx512", .aim 60), ("fastpq_dsa_hint_c87_avx512", .hintC 60), ("fastpq_dsa_verify_c87_avx512", .verifyC)] := by decide +kernel
theorem avx512_stands : ∀ e ∈ called Text.avx512, Build.Stands ⟨false, avx512Asm, Text.avx512⟩ (fun _ => True)
    (fun i o => Math.Dsa.Below 2 (Dsa.small i) → (Dsa.x86 16).target.C o (Dsa.small i)) e.1 e.2 := fun e he => by
  have := avx512Calls.eq ▸ avx512Calls.sub e he
  clear he
  revert e
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and, Build.Stands]
  exact ⟨⟨edge_x86, by simp [avx512Asm], Edge.copy_avx2⟩, ⟨_, Means.has Dsa.avx512.aim44.means (by simp [avx512Asm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.avx512.hint_c44.means (by simp [avx512Asm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.avx512.verify_c44.means (by simp [avx512Asm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.avx512.aim65.means (by simp [avx512Asm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.avx512.hint_c65.means (by simp [avx512Asm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.avx512.verify_c65.means (by simp [avx512Asm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.avx512.aim87.means (by simp [avx512Asm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.avx512.hint_c87.means (by simp [avx512Asm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.avx512.verify_c87.means (by simp [avx512Asm]) (by decide +kernel)⟩⟩
end PQ.Top
