import LowerBounds.Trapdoor.Proof.Parts
/-! # The theorems on short inner proofs -/
namespace LowerBounds.Trapdoor
variable {Γ : Scheme} {u : ℕ}

theorem count : CountClaim (Γ := Γ) (u := u) := count_claim
theorem hides : HidesClaim (Γ := Γ) (u := u) := hides_claim
theorem looksReal : LooksRealClaim (Γ := Γ) (u := u) := looks_real_claim
theorem trapdoor : TrapdoorClaim (Γ := Γ) (u := u) := trapdoor_claim
theorem entropy : EntropyClaim := entropy_claim
theorem mldsa65 : Mldsa65Claim (u := u) := mldsa65_claim
theorem mldsa65Trapdoor : Mldsa65TrapdoorClaim (u := u) := mldsa65_trapdoor_claim

end LowerBounds.Trapdoor
