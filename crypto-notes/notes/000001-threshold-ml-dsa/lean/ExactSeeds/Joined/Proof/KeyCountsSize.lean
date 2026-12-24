import ExactSeeds.Joined.Statement.KeyClaims
import ExactSeeds.Joined.Proof.Size
/-! The terms for many keys at the ring sizes of the design. -/
noncomputable section
namespace ExactSeeds.Joined.Proof
open Common

set_option exponentiation.threshold 600 in
theorem keysSize : KeysSize := by
  intro Γ G S A l l' m n P rings cap P' rings' sub sized cap' calls tests approvals
  refine ⟨SeedEngine.Proof.whole_paired P rings cap, ?_⟩
  have s := size Γ G (S.J A) l' n P' rings' sub sized cap' calls tests approvals
  have a : n.batch.hashes ≤ 2 ^ 128 := le_trans (Nat.le_add_right _ _) cap'.1
  have b : n.hashes ≤ 2 ^ 128 := le_trans (Nat.le_add_right _ _) calls
  have c : ((n.batch.hashes + n.hashes : ℕ) : ℝ) ≤ 2 ^ 129 := by exact_mod_cast (by omega : n.batch.hashes + n.hashes ≤ 2 ^ 129)
  have d : ((n.batch.hashes + n.hashes : ℕ) : ℝ) / 2 ^ 256 ≤ 1 / 2 ^ 127 := (div_le_div_of_nonneg_right c (by positivity)).trans (by norm_num)
  linarith
end ExactSeeds.Joined.Proof
