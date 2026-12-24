import Ml87.ShortLived.Statement.Many
import Ml87.ShortLived.Statement.Rows
-- A copy of `ShortLived.Statement.ManyRows` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Many signers at the rows of the specification -/
noncomputable section
namespace ShortLived.Many
open Common ShortLived

/-- The widths of the secret of MLWE-G, under the posterior widths 6.5 and 4.2, and the widest to one decimal that
the rows admit. MLWE-G at these widths has an estimate and no proof (`Ml87.Main`). -/
def sigma0 : ℝ × ℝ := (6.1, 3.3)
/-- At each row the share given its copy splits at `sigma0`, and for at most `2^40` signers each factor of the bound is at
most `1 + 2^-23`. -/
def RowsSplit : Prop := ∀ w ∈ rows, ∀ cap ≤ w.cap, Splits (w.signer cap) w.widths sigma0 ∧ ∀ k ≤ 2 ^ 40,
  let S := w.signer cap; let eS : ℝ := 1 / 2 ^ 77
  0 ≤ preFactor S eS ∧ 1 ≤ stepFactor S eS ∧ stepFactor S eS ^ k ≤ 1 + 1 / 2 ^ 23 ∧
    stepFactor S eS ^ k * preFactor S eS ≤ 1 + 1 / 2 ^ 23
/-- **The bound at the rows**, for at most `2^40` signers and `2^128` calls of `H` in all: MLWE-G once for each signer and
ML-DSA-87's own SelfTargetMSIS once. The secret of MLWE-G has the widths (6.1, 3.3), where the stock secret has the deviation
1.41, and no relation to ML-DSA-87's own MLWE is claimed. -/
def AtRows : Prop := ∀ w ∈ rows, ∀ cap ≤ w.cap, ∀ U ≤ 2 ^ 40, ∀ (𝒜 : Adversary (w.signer cap)) (q m : ℕ),
  calls (w.signer cap) U q m ≤ 2 ^ 128 → (∀ a, (𝒜 a).Calls Move.isHash q) →
  (∀ a, Leaves (fun r => r.2.2.length ≤ m) (𝒜 a)) →
  chance (w.signer cap) U 𝒜 ≤ (1 + 1 / 2 ^ 23) * (∑ j ∈ Finset.range U, max 0 (mlweG sigma0 (toKeyG w.widths sigma0 U j 𝒜)) +
    World.rom.stmsis87 (toSisMany w.widths U 𝒜)) + 1 / 2 ^ 149
/-- **The same against quantum adversaries** with `q` calls of `H` in superposition, in `d` layers, and `h` classical calls, where
`C` bounds the classical calls and `N` all calls. At `N = 2^128` the last term is `2^-171` for `d + C = 2^80` and `2^-123` for
`d + C = 2^128`. It is at least 1 from `N = 2^169` on at `d + C = N`, and under the premise on `C` from `2^227` on at `U = 2^40`
and from `2^247` on at each `U`. By estimate, a search among challenges puts the SelfTargetMSIS term near `d N / 2^257`, so the
claim says nothing once `d N` nears `2^257`, near `N = 2^129` at full depth. The game and the reductions run the adversary's classical shadow,
and `Many.Solvers` says that each reduction is then a quantum program. That `C` covers a reduction's own calls too (at most
`4 cap` for each signer and `7 m + 2` at the end) is read from its code, and no claim states it: `Many.Solvers` counts them for
each move of the adversary, and no premise here bounds the moves. -/
def AtRowsQuantum : Prop := ∀ w ∈ rows, ∀ cap ≤ w.cap, ∀ U ≤ 2 ^ 40,
  ∀ (𝒜 : Quantum.Attacker (Rho × Mat) (Move (Pad w.b) (Mat × Pad w.b)) Move.Reply (ℕ × Bytes × List Sig)) (q d h m C N : ℕ),
  h + 8 * m + 30000 * (U + 1) ≤ C → q + C ≤ N → d ≤ q → N ≤ 2 ^ 256 → 𝒜.Caps Move.isHash 1 q d h →
  (∀ a, Leaves (fun r => r.2.2.length ≤ m) (𝒜.shadow a)) →
  chance (w.signer cap) U 𝒜.shadow ≤ (1 + 1 / 2 ^ 23) *
      (∑ j ∈ Finset.range U, max 0 (mlweG sigma0 (toKeyG (S := w.signer cap) w.widths sigma0 U j 𝒜.shadow)) +
        World.rom.stmsis87 (toSisMany (S := w.signer cap) w.widths U 𝒜.shadow)) + 1 / 2 ^ 149 + (d + C) * N ^ 2 / 2 ^ 507
end ShortLived.Many
