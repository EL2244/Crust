import Proof.Code.kem_avx512y
import Proof.Code.dsa_avx512y
import Proof.Code.dsa_avx2
import Proof.Code.EdgeX86
import Proof.Code.KeccakAvx512y
import Proof.Dsa.avx512y.aim44
import Proof.Dsa.avx512y.hint_c44
import Proof.Dsa.avx512y.verify_c44
import Proof.Dsa.avx512y.aim65
import Proof.Dsa.avx512y.hint_c65
import Proof.Dsa.avx512y.verify_c65
import Proof.Dsa.avx512y.aim87
import Proof.Dsa.avx512y.hint_c87
import Proof.Dsa.avx512y.verify_c87
import Proof.Edge.Copy
import Proof.Top.Called
import Gen.Asm.avx512y
import Proof.Text.avx512y
namespace PQ.Top
open PQ.Code
c_called avx512yCalls Text.avx512y
theorem avx512yCalls.eq : among ("" :: avx512yCalls.known) = [("fastpq_edge_copy_avx2", .copy false), ("fastpq_dsa_aim44_avx512y", .aim 39), ("fastpq_dsa_hint_c44_avx512y", .hintC 39), ("fastpq_dsa_verify_c44_avx512y", .verifyC), ("fastpq_dsa_aim65_avx512y", .aim 49), ("fastpq_dsa_hint_c65_avx512y", .hintC 49), ("fastpq_dsa_verify_c65_avx512y", .verifyC), ("fastpq_dsa_aim87_avx512y", .aim 60), ("fastpq_dsa_hint_c87_avx512y", .hintC 60), ("fastpq_dsa_verify_c87_avx512y", .verifyC)] := by decide +kernel
theorem avx512y_stands : ∀ e ∈ called Text.avx512y, Build.Stands ⟨false, avx512yAsm, Text.avx512y⟩ (fun _ => True)
    (fun i o => Math.Dsa.Below 2 (Dsa.small i) → (Dsa.x86 8).target.C o (Dsa.small i)) e.1 e.2 := fun e he => by
  have := avx512yCalls.eq ▸ avx512yCalls.sub e he
  clear he
  revert e
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and, Build.Stands]
  exact ⟨⟨edge_x86, by simp [avx512yAsm], Edge.copy_avx2⟩, ⟨_, Means.has Dsa.avx512y.aim44.means (by simp [avx512yAsm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.avx512y.hint_c44.means (by simp [avx512yAsm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.avx512y.verify_c44.means (by simp [avx512yAsm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.avx512y.aim65.means (by simp [avx512yAsm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.avx512y.hint_c65.means (by simp [avx512yAsm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.avx512y.verify_c65.means (by simp [avx512yAsm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.avx512y.aim87.means (by simp [avx512yAsm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.avx512y.hint_c87.means (by simp [avx512yAsm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.avx512y.verify_c87.means (by simp [avx512yAsm]) (by decide +kernel)⟩⟩
end PQ.Top
