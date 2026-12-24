import Common.Channels.Proof.Top
import Common.Channels.Proof.Goals
import Common.Channels.Proof.GlueIdeal
import Common.Channels.Proof.Digests
/-! # All parts but the core -/
namespace Common.Channels
/-- The claim rests on the bound for the two hosts of channels alone. -/
theorem realizes_of_core (h : ∀ (τ : Threshold.Types) [LinearOrder τ.Id] (O : Type) (RO : O → Type) (ρ : Rounds τ.Id)
    (Γ : Suite ρ) (E : Env O RO), CoreBound E Γ) : Realizes :=
  realizes_of (fun _ _ _ _ _ _ E => digests E) (fun _ _ _ _ _ _ _ _ M E => glueIdeal M E) h
end Common.Channels
