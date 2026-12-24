import Proof.Code.kem_neon
import Proof.Code.dsa_neon
import Proof.Code.dsa_sample_neon
import Proof.Code.dsa_wide
import Proof.Code.dsa_windows
import Proof.Code.EdgeA64
import Proof.Code.KeccakApple
import Proof.Dsa.neon.aim44
import Proof.Dsa.neon.hint_c44
import Proof.Dsa.neon.aim65
import Proof.Dsa.neon.hint_c65
import Proof.Dsa.neon.aim87
import Proof.Dsa.neon.hint_c87
import Proof.Dsa.wide.verify_c44
import Proof.Dsa.wide.verify_c65
import Proof.Dsa.wide.verify_c87
import Proof.Edge.Copy
import Proof.Top.Called
import Gen.Asm.apple
import Proof.Text.apple
namespace PQ.Top
open PQ.Code
c_called appleCalls Text.apple
theorem appleCalls.eq : among ("" :: appleCalls.known) = [("fastpq_edge_copy_neon", .copy true), ("fastpq_dsa_aim44_neon", .aim 39), ("fastpq_dsa_hint_c44_neon", .hintC 39), ("fastpq_dsa_aim65_neon", .aim 49), ("fastpq_dsa_hint_c65_neon", .hintC 49), ("fastpq_dsa_aim87_neon", .aim 60), ("fastpq_dsa_hint_c87_neon", .hintC 60), ("fastpq_dsa_verify_c44_wide", .verifyC), ("fastpq_dsa_verify_c65_wide", .verifyC), ("fastpq_dsa_verify_c87_wide", .verifyC)] := by decide +kernel
theorem apple_stands : ∀ e ∈ called Text.apple, Build.Stands ⟨true, appleAsm, Text.apple⟩ (fun _ => True)
    (fun i o => Math.Dsa.Below 2 (Dsa.small i) → (Dsa.neon).target.C o (Dsa.small i)) e.1 e.2 := fun e he => by
  have := appleCalls.eq ▸ appleCalls.sub e he
  clear he
  revert e
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and, Build.Stands]
  exact ⟨⟨edge_a64, by simp [appleAsm], Edge.copy_neon⟩, ⟨_, Means.has Dsa.neon.aim44.means (by simp [appleAsm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.neon.hint_c44.means (by simp [appleAsm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.neon.aim65.means (by simp [appleAsm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.neon.hint_c65.means (by simp [appleAsm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.neon.aim87.means (by simp [appleAsm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.neon.hint_c87.means (by simp [appleAsm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.wide.verify_c44.means (by simp [appleAsm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.wide.verify_c65.means (by simp [appleAsm]) (by decide +kernel)⟩, ⟨_, Means.has Dsa.wide.verify_c87.means (by simp [appleAsm]) (by decide +kernel)⟩⟩
end PQ.Top
