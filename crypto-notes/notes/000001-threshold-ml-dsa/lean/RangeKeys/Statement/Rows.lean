import RangeKeys.Statement.Claims
import ShortLived.Statement.Rows
/-! # Range keys at the rows of the specification -/
noncomputable section
namespace RangeKeys
open Common ShortLived Finset

/-- The setting takes its widths, budget, bits and radius from the row `r`, and wants at most the row's cap of nonces.
Safety holds on any row. The specification takes the row for `T = D`, so that honest sums pass the verifier. -/
def Setting.OnRow (G : Setting) (r : Row) : Prop :=
  r ∈ rows ∧ G.share = r.share ∧ G.nonce = r.nonce ∧ G.B = r.B ∧ G.b = r.b ∧ G.R = r.R ∧ G.L ≤ r.cap
/-- ML-DSA-65's MLWE and SelfTargetMSIS (two calls of `H`), summed over the `U` sessions that the game allows. So a bound with this term
loses a factor `U` against one instance. -/
def stock {G : Setting} (E : Fin G.f ↪ Party G) (𝒜 : Adversary G) (W : Widths) : ℝ :=
  ∑ τ, (max 0 (World.rom.mlwe65 (toKey W (toOne E 𝒜 τ))) + World.rom.stmsis65 (toSis W (toOne E 𝒜 τ)))
/-- **The bound with numbers**, on ideal channels. For up to `2^40` sessions and `2^13` lots a dealer, a classical adversary with `c ≤ 2^130` calls
in all (twice its own calls of the hashes, and those that the parties add) forges at most as often as the identity keys,
MSIS and 1.004 times the stock instances allow, plus `2^-250`. -/
def AtRows : Prop := ∀ (G : Setting) E w, G.Fit E w → ∀ r, G.OnRow r → G.U ≤ 2 ^ 40 → G.Λ ≤ 2 ^ 13 →
  ∀ (𝒜 : Adversary G) (k n m : ℕ), Asks 𝒜 n m → (∀ i, Law.Calls Move.isHash (𝒜 i) k) → 2 * k + G.extra w n m ≤ 2 ^ 130 →
  chance 𝒜 Ending.Forged ≤ outer 𝒜 m + 1.004 * stock E 𝒜 r.widths + 1 / 2 ^ 250
end RangeKeys
