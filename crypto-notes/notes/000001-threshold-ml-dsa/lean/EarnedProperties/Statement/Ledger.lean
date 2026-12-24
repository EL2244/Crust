import RimeCapped.Statement.Any.Continuous
import RimeCapped.Statement.Counts
/-! # A leak is not worth earning: Proposition 5 (b) of proofs/rime-earned.md

The ledger is that of RimeCapped/Statement/Row, which serves one signer set and any set. The premise on counts asks that it holds at each honest signer
(Books.Within). On grid pieces the base reads MLWE at the variance σ̂² - 2^-18, where 1/σ̂² = 1/σ² + g Π (kept, with g = 1 for one set and g = N - T + 1 holders for any set).

The claim is the two inequalities of Slight. They bound the untested share and the tested width, and not attempts or bytes. They need no ledger at υ = 0 or at r ≥ 1, and they force a small
untested share only if r is far under 1, so if σ̂ is held at a width where MLWE is assumed hard and Q is far above the counts of the written rows. The written rows with a ledger have r from 0.015 to 1.19 at
their own Q (computed outside Lean), which caps the runs of InRuns. AtLength reads the claim at the Q of earned responses. -/
noncomputable section
namespace EarnedProperties
open Classical Finset Common RimeCapped Row

/-- The conclusion for one part, with the untested share υ, the width σ of a piece, the budget Π, the bound V̄ on the variances, Q responses and τ' terms in a challenge. -/
def Slight (υ σ pool V : ℝ) (g Q : ℕ) (τ : ℝ) : Prop := let hat := kept σ (g * pool); let r := V / (g * Q * τ * hat)
  υ ^ 2 < r ∧ (1 - r) * hat ≤ (1 - υ) ^ 2 * σ ^ 2
/-- **The trace of the charges.** If the ledger holds after Q responses on challenges of squared length at least τ', each budget is at least Q υ_b² τ'/V̄_b. -/
def Charges : Prop := ∀ ρ : Row, ρ.Ledgered → ∀ (b : Books ρ) (Q : ℕ) (τ V1 V2 : ℝ), b.Holds 0 → Q ≤ b.charged.length →
  (∀ y ∈ b.charged, τ ≤ ∑ k, (y.2 k : ℝ) ^ 2) → ρ.V1 ≤ V1 → ρ.VA ≤ V2 → 0 ≤ τ → Q * ρ.υ1 ^ 2 * τ / V1 ≤ ρ.pool1 ∧ Q * ρ.υ2 ^ 2 * τ / V2 ≤ ρ.pool2
/-- **Proposition 5 (b)** for any g ≥ 1 and any widths. -/
def NotWorth : Prop := ∀ ρ : Row, ρ.Ledgered → ∀ (b : Books ρ) (g Q : ℕ) (τ V1 V2 σ1 σ2 : ℝ), b.Holds 0 → Q ≤ b.charged.length →
  (∀ y ∈ b.charged, τ ≤ ∑ k, (y.2 k : ℝ) ^ 2) → ρ.V1 ≤ V1 → ρ.VA ≤ V2 → 0 < τ → 1 ≤ g → 1 ≤ Q → 0 < σ1 → 0 < σ2 →
  Slight ρ.υ1 σ1 ρ.pool1 V1 g Q τ ∧ Slight ρ.υ2 σ2 ρ.pool2 V2 g Q τ
/-- **The same in the games under two counts.** At a row that meets the premises on parameters (Fit for one set, Any.Fit for any set), each run in which an
honest signer gives Q ≥ 1 responses has the conclusion at τ' = 49,
against any caller and on any answers of the oracles. So a row has it once one such run exists. -/
def InRuns : Prop :=
  (∀ ρ κ, Fit ρ κ → ∀ (D : Draws ρ) i a x (p : Prog (Move ρ) (Move.Reply D) Forgery) Q, 1 ≤ Q →
    Leaves (fun r => Q ≤ r.2.books.res → Slight ρ.υ1 ρ.σ1 ρ.pool1 ρ.V1 1 Q 49 ∧ Slight ρ.υ2 ρ.σ2 ρ.pool2 ρ.VA 1 Q 49)
      (p.serve (answer D i a x) ⟨none, none, [], .empty, [], []⟩)) ∧
  ∀ G κ ℓ, Any.Fit G κ ℓ → ∀ (D : Any.Draws G) a key (p : Prog (Any.Move G) (Any.Move.Reply D) Forgery) Q, 1 ≤ Q →
    Leaves (fun r => ∀ i, Q ≤ (r.2.books i).res →
        Slight G.ρ.υ1 G.σ1 G.ρ.pool1 G.ρ.V1 (Any.holders G) Q 49 ∧ Slight G.ρ.υ2 G.σ2 G.ρ.pool2 G.ρ.VA (Any.holders G) Q 49)
      (p.serve (Any.answer D a key) ⟨none, none, [], fun _ => .empty, [], []⟩)
/-- **In numbers,** at the variances of row 3 of Table 6 (17 of 17), τ' = 48 and one response for 1.25 · 852 attempts among 2^44. If σ̂ is at least (5.19, 1.721), then υ_b² < 1.1 · 10^-4, and the
tested variance is at least 1 - 1.1 · 10^-4 of σ̂_b². No written row has a ledger that reaches this Q. -/
def AtLength : Prop := ∀ x ∈ [((32985 : ℝ), (5.19 : ℝ)), (15765, 1.721)], ∀ (υ σ pool : ℝ) (Q : ℕ), 2 ^ 44 / 1065 ≤ Q → x.2 ^ 2 ≤ kept σ pool →
  Slight υ σ pool (x.1 ^ 2) 1 Q 48 → υ ^ 2 < 1.1e-4 ∧ (1 - 1.1e-4) * kept σ pool ≤ (1 - υ) ^ 2 * σ ^ 2
end EarnedProperties
