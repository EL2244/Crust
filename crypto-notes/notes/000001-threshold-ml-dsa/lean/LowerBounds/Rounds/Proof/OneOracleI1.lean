import LowerBounds.Rounds.Proof.OneOracleOmit
import LowerBounds.Rounds.Proof.OneOracleGuess
/-! The host after the average, with both couplings in place. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle Fips204

variable {n ℓ nb : ℕ} {Ω St Msg Cl : Type} [Inhabited St]

namespace Signer
variable (S : Signer n ℓ nb Ω St Msg) (X₀ : Xof) (b : Bound) (c₀ : Chal) (T : Move (Pk × (Fin n → St)) Cl) (D f : ℕ)

/-- **The host, after the average.** If each forger with a guess against the coordinator costs at least $2^{192}$ calls
for each success, some coalition of the coordinator and `f` hosts lists, on average over the family, with the share
`f (σ - 2^{-11})/(n - 1)`. -/
theorem one_oracle_host [Fintype Ω] [Nonempty Ω] (hℓ : 1952 ≤ ℓ) (hnb : 64 ≤ nb) {Q q K : ℕ}
    (hB : S.Bounded X₀ T D f Q q K) (hf : 0 < f) (hfn : f + 1 < n) (σ : ℝ) (hσ : σ ≤ S.signs X₀ b c₀ T D f)
    (hlev : ∀ t ≤ q, S.guess X₀ b D t * 2 ^ 192 ≤ Q + q + 4) (hQq : Q + q ≤ 2 ^ 90) :
    ∃ F ∈ S.sets f, f * (σ - 1 / 2 ^ 11) / (n - 1) ≤ avg fun r : Fam ℓ nb =>
      pr fun x : Str 64 × Ω × (Str 64 → W1 → Str 48) => S.famHashesE X₀ b c₀ T D F r x.1 x.2.1 x.2.2 :=
  S.one_oracle_lists' X₀ b c₀ T D f hℓ hnb hB hf hfn σ hσ (S.fam_lone_le X₀ b c₀ D hℓ hnb hB hQq) hlev hQq

end Signer
end LowerBounds.Rounds
