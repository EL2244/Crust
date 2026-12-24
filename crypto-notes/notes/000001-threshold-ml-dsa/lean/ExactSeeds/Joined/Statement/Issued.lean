import ExactSeeds.Joined.Statement.Played
/-! # Keys that are not odd sign often

`KeySigns` bounds the chance of a signature or an odd key. This file bounds the chance of a signature by the chance that the stored key is not odd.
The limits in the header of `Statement.Played` hold here too. No claim says how many keys are odd under a given hash. -/
noncomputable section
namespace ExactSeeds.Joined
open Classical Finset Function Common Suite
open Shares (Engine)

/-- **A key is stored, and the chance of a signature is at least the rate of one pass times the chance that the key is not odd.** -/
def KeyIssues : Prop := ∃ Γ, Nine Γ ∧ ∀ expandA : Rho → Mat, ∃ (G : Engine Γ) (S : Suite Γ G), S.Full expandA ∧
  ∀ (H : Bytes → Out) (msg : Bytes) (C : Finset G.H) (U : SeedEngine.Sets G.H Γ.f), C ⊆ U.1 →
  ∃ B : (S.under C U).Forger, Suite.Keeps B fewKeys fewUnder ∧
    1 - 1 / 2 ^ 60 ≤ keysChance (S := S.under C U) H C B (Stored (S := S.under C U) C) ∧
    0.132 * keysChance (S := S.under C U) H C B (fun a _ _ => ¬ Odd (S := S.under C U) H a.1 msg) - 1 / 2 ^ 60 ≤
      keysChance (S := S.under C U) H C B fun a m st => a.2.1 = msg ∧ Issued (S := S.under C U) H C a m st
end ExactSeeds.Joined
