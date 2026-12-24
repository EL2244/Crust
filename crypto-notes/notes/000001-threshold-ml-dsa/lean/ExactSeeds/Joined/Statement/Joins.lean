import ExactSeeds.Joined.Statement.Claims
/-! # Sizes at the names that callers can count

The names of `Counts` are the distinct inputs of batches that parties take, and an input that one party alone takes counts. A coordinator can
give each holder an input of its own, so callers that count their own joins bound the names by the sum of their counts. If each of at most 31 holders stops at
`2⁶²` joins, as code/yedoma asks, the sum is under `2⁶⁷` and can pass the `2⁶⁴` of `Size`. -/
noncomputable section
namespace ExactSeeds.Joined
open Common
open Shares (Engine)

/-- The counts with no names. -/
def Counts.unnamed (n : Counts) : Counts := { n with batch := { n.batch with names := 0 } }
/-- **Sizes at `2⁶⁸` names.** With the sizes and the other caps of `Size`, the sum stays under `2⁻¹²⁰`. -/
def SizeAtJoins : Prop := ∀ (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (l : ℕ) (n : Counts), J.E.Paired l → J.E.Rings l J.X.used →
  J.X.rowed ⊆ J.X.used → G.Sized → n.unnamed.batch.Capped J.X → n.batch.names ≤ 2 ^ 68 → n.runs.calls ≤ 2 ^ 128 → n.tests ≤ 2 ^ 80 →
  n.approvals ≤ 2 ^ 80 → J.term n (q ^ 11) + G.bound n.runs (q ^ 11) < 1 / 2 ^ 120
end ExactSeeds.Joined
