import Rime.Mldsa87.Model.StampedSigning
import Rime.Mldsa87.Proof.KeyGeneration.Plan
open Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Keygen
open Classical Finset Shared.Games Common
/-- A bound on the calls of one step of the stamped signer. -/
def signerWork (ρ : Row) : ℕ := 2 * ρ.slots + (ρ.n + 7) * (ρ.K + 1)
def SignerFits : Prop := ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n),
  1 ≤ ρ.t → ρ.t ≤ ρ.n → W.h ∉ W.C → W.C ⊆ C'.1 → dealer C' = some ld → W.qRun ≤ 2 ^ 256 →
  (∀ x c m rnd s, W.identity.sign (W.identity.gen x).2 c m rnd = some s → W.identity.verify (W.identity.gen x).1 c m s) →
  Fit (signer ρ W) C' ld (signerWork ρ)
def Met : Prop := (∀ q, Pos (Gains.counted q)) ∧ (∀ q d h, Pos (Gains.quantum q d h)) ∧
  ∀ z ∈ [(2, 2, 1), (2, 3, 1), (3, 5, 2), (4, 5, 3)], ∀ ρ : Row, ρ.t = z.1 → ρ.n = z.2.1 →
    ∃ (W : World ρ.n) (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n), #W.C = z.2.2 ∧
      0 < W.qG ∧ 0 < W.qRun ∧ 0 < W.qOff ∧ 0 < W.qC ∧ 0 < W.qS ∧ Fit (signer ρ W) C' ld (signerWork ρ) ∧
      ∃ (A : Attacker (signer ρ W)) (q N : ℕ), (Gains.counted q).Bounds Call.isOra A ∧ Sends Call.isOra A N
end Rime.Mldsa87.Keygen
