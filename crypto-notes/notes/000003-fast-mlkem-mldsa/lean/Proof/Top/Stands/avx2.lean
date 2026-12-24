import Proof.Code.kem_avx2
import Proof.Code.dsa_avx2
import Proof.Code.dsa_avx512y
import Proof.Code.EdgeX86
import Proof.Code.KeccakAvx2
import Proof.Dsa.avx2.aim44
import Proof.Dsa.avx2.hint_c44
import Proof.Dsa.avx2.verify_c44
import Proof.Dsa.avx2.aim65
import Proof.Dsa.avx2.hint_c65
import Proof.Dsa.avx2.verify_c65
import Proof.Dsa.avx2.aim87
import Proof.Dsa.avx2.hint_c87
import Proof.Dsa.avx2.verify_c87
import Proof.Edge.Copy
import Proof.Top.Called
import Gen.Asm.avx2
import Proof.Text.avx2
namespace PQ.Top
open PQ.Code
c_called avx2Calls Text.avx2
theorem avx2Calls.eq : among ("" :: avx2Calls.known) = [("fastpq_edge_copy_avx2", .copy false), ("fastpq_dsa_aim44_avx2", .aim 39), ("fastpq_dsa_hint_c44_avx2", .hintC 39), ("fastpq_dsa_verify_c44_avx2", .verifyC), ("fastpq_dsa_aim65_avx2", .aim 49), ("fastpq_dsa_hint_c65_avx2", .hintC 49), ("fastpq_dsa_verify_c65_avx2", .verifyC), ("fastpq_dsa_aim87_avx2", .aim 60), ("fastpq_dsa_hint_c87_avx2", .hintC 60), ("fastpq_dsa_verify_c87_avx2", .verifyC)] := by decide +kernel
theorem avx2_stands : ∀ e ∈ called Text.avx2, Build.Stands ⟨false, avx2Asm, Text.avx2⟩ (fun _ => True)
    (fun i o => Math.Dsa.Below 2 (Dsa.small i) → (Dsa.x86 8).target.C o (Dsa.small i)) e.1 e.2 := fun e he => by
  have := avx2Calls.eq ▸ avx2Calls.sub e he
  clear he
  revert e
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and, Build.Stands]
  exact ⟨⟨edge_x86, by simp [avx2Asm], Edge.copy_avx2⟩, ⟨_, Means.has Dsa.avx2.aim44.means (by simp [avx2Asm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.avx2.hint_c44.means (by simp [avx2Asm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.avx2.verify_c44.means (by simp [avx2Asm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.avx2.aim65.means (by simp [avx2Asm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.avx2.hint_c65.means (by simp [avx2Asm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.avx2.verify_c65.means (by simp [avx2Asm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.avx2.aim87.means (by simp [avx2Asm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.avx2.hint_c87.means (by simp [avx2Asm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.avx2.verify_c87.means (by simp [avx2Asm]) (by decide +kernel)⟩⟩
end PQ.Top
