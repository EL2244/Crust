import MoulinMajority.Model.Bytes.Game
open Common.Hop Moulin.Proof.Box
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
variable {G : Setup} (k : Kit G) {α : Type} (last : α → State G → X Bool)

theorem gf_raise_hash (x : Bytes) (s : (onBytes k last).σ) :
    raise ((onBytes k last).host (.fn (.hash x)) s) = .ask (.inr (.inl (.hash x))) fun y => .ret (y, s) := rfl
theorem gf_raise_ora (z : Ora) (s : (onBytes k last).σ) :
    raise ((onBytes k last).host (.ora z) s) = .ask (.inl (.inr (.inr z))) fun y => .ret (y, s) := rfl
theorem gf_hash (tab : (z : (onBytes k last).Z) → (onBytes k last).V z) (x : Bytes) (s s' : (onBytes k last).σ) (r) :
    (r, s') ∈ (fixed tab (raise ((onBytes k last).host (.fn (.hash x)) s))).support ↔ r = tab (.inr (.inl (.hash x))) ∧ s' = s := by
  rw [gf_raise_hash]
  show (r, s') ∈ (PMF.pure (tab (.inr (.inl (.hash x))), s)).support ↔ _
  exact (PMF.mem_support_pure_iff _ _).trans Prod.ext_iff
theorem gf_ora (tab : (z : (onBytes k last).Z) → (onBytes k last).V z) (z : Ora) (s s' : (onBytes k last).σ) (r) :
    (r, s') ∈ (fixed tab (raise ((onBytes k last).host (.ora z) s))).support ↔ r = tab (.inl (.inr (.inr z))) ∧ s' = s := by
  rw [gf_raise_ora]
  show (r, s') ∈ (PMF.pure (tab (.inl (.inr (.inr z))), s)).support ↔ _
  exact (PMF.mem_support_pure_iff _ _).trans Prod.ext_iff
end MoulinMajority.OnBytes.Witness
