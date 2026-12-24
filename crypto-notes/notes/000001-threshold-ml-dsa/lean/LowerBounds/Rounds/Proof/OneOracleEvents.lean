import LowerBounds.Rounds.Proof.OneOracleHybrid
/-! Two more events of the family: the session signs with a stream that suffices, and the session signs at a point that
no host but the coordinator queries in a useful step. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle Fips204

variable {n ℓ nb : ℕ} {Ω St Msg Cl : Type} [Inhabited St]

namespace Signer
variable (S : Signer n ℓ nb Ω St Msg) (X₀ : Xof) (b : Bound) (c₀ : Chal) (T : Move (Pk × (Fin n → St)) Cl) (D f : ℕ)

/-- The session signs at `w` with a stream that suffices for SampleInBall, and the signature moves for each set `F` with a host that queries `(μ, w)` in a useful step. -/
def famSignsOk (r : Fam ℓ nb) (μ : Str 64) (ω : Ω) (H : Str 64 → W1 → Str 48) : Prop :=
  let s := S.famSetup r ω H
  let O := S.famO r ω μ H
  ∃ σ w, (S.session (r.2 μ) (fun _ _ => True) s.1.2 D).run O = some σ ∧
    (famFmt X₀ b c₀ r s.1.1).Lands (H μ) (some σ) w ∧
    (∀ F ∈ S.sets f, (∃ e ∈ (S.session (r.2 μ) (S.net.Useful D) s.1.2 D).tr O, e.2 ∈ F ∧ asPoint e.1 = some (μ, w)) →
      Moves X₀ b c₀ T (S.view F s.1) w ((famFmt X₀ b c₀ r s.1.1).chal σ.1) σ.2) ∧
    sampleInBall ml65 (withStream X₀ (streamsOf r.1)) b σ.1.1 ≠ none

/-- The session signs at `w` with a stream that suffices, and only the coordinator queries `(μ, w)` in useful steps. -/
def famLoneE (r : Fam ℓ nb) (μ : Str 64) (ω : Ω) (H : Str 64 → W1 → Str 48) : Prop :=
  let s := S.famSetup r ω H
  let O := S.famO r ω μ H
  ∃ σ w, (S.session (r.2 μ) (fun _ _ => True) s.1.2 D).run O = some σ ∧
    (famFmt X₀ b c₀ r s.1.1).Lands (H μ) (some σ) w ∧
    sampleInBall ml65 (withStream X₀ (streamsOf r.1)) b σ.1.1 ≠ none ∧
    ∀ e ∈ (S.session (r.2 μ) (S.net.Useful D) s.1.2 D).tr O, asPoint e.1 = some (μ, w) → e.2 = S.coord

end Signer
end LowerBounds.Rounds
