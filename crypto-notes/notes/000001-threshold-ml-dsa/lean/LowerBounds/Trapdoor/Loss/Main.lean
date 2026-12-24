import LowerBounds.Trapdoor.Loss.Proof.Probe
/-! # The theorems on extractors that lose a factor -/
namespace LowerBounds.Trapdoor
variable {Γ : Scheme} {u : ℕ}

theorem loss : LossClaim (Γ := Γ) (u := u) := loss_claim
theorem given : GivenClaim (Γ := Γ) (u := u) := given_claim
theorem fixed : FixedClaim (Γ := Γ) (u := u) := fixed_claim
theorem mldsa65Loss : Mldsa65LossClaim (u := u) := mldsa65_loss_claim

end LowerBounds.Trapdoor
