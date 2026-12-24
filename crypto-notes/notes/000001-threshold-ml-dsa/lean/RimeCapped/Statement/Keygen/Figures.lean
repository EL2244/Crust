import RimeCapped.Statement.Rows
import RimeCapped.Statement.Keygen.Claim
/-! # Theorem 1 with key generation, in numbers -/
noncomputable section
namespace RimeCapped.Keygen
open Classical Finset Function Common

/-- **At the eight rows,** for nearly 2^128 calls of the oracles, 2^63 moves and 2^24 runs, if at least 36% of the draws pass the key check. No claim shows
this rate, and the specification estimates 77% to 93%. With all
advantages at 0 the bound is 2^-98. The room under 2^128 holds the calls of honest parties and of the reductions. -/
def FiguresWithKeys : Prop := ∀ r ∈ rows, ∀ t : Tests r, t.Sound → ∀ nonce finer : ℝ, nonce + finer ≤ 1 / 2 ^ 59 →
  ∀ D : Draws (r.row t), D.Near (r.choice nonce finer) → 0.36 ≤ D.passRate → ∀ S W, Premises S W D → W.qG ≤ 2 ^ 24 → W.qRun ≤ 2 ^ 24 →
  ∀ i ∉ W.C, ∀ w (A : Attacker (signer S W D)) q N, Bounded A q N → q + 2 ^ 110 ≤ 2 ^ 128 → N ≤ 2 ^ 63 →
    (game _ (winAt S W D w i)).chance A ≤ 1 / 2 ^ 98 + identityTerms A + ∑ k ∈ range W.qG, let B := front D i (stage i k A)
      kemTerms w i k A + prfTerms w i k A + 2 ^ (r.shown.factor : ℝ) * (keyTerm D w B ^ r.power +
        flip (r.row t) w * Common.World.rom.stmsis65 (toTarget D B) ^ r.power) / D.passRate
end RimeCapped.Keygen
