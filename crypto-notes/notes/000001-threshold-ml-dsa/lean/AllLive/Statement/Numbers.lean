import AllLive.Statement
/-! # The all-live signer: Theorem 1 of proofs/all-live.md with numbers at one row

At the stock row for 3 of 5 the table's costs are proved, so the bound of Theorem 1 has no premise on the table. The
order is 128 and the cap on sessions is at most `2^64`. The advantages are those of solvers that do the honest parties'
work beside the adversary's, which no claim counts. -/
noncomputable section
namespace AllLive
open Classical Common Finset

/-- The stock row for 3 of 5 with a KEM, a corrupt set and caps. -/
abbrev threeOfFive (κ : Kem) (C : Finset stock3of5.Party) (qc qs : ℕ) : Setting := ⟨stock3of5, κ, C, qc, qs⟩
/-- The premises of `Claim` on the sets and counts, with the cap on sessions. -/
structure Capped (G : Setting) (S : Finset G.Party) (A : Adversary G) (Qh : ℕ) : Prop where
  (few : #G.C < 3) (apart : Disjoint S G.C) (hidden' : #S = 3) (sessions : 1 ≤ G.qs ∧ G.qs ≤ 2 ^ 64)
  (counts : ∃ q M, Counted A q M ∧ G.qc ≤ M ∧ q + G.r.work * (M + 2) ≤ Qh)
/-- The bound, for a lower bound `c` on the chance that a piece passes its test. The samplers cost the factor 1.001, and
releases, accept bits and images the factor 1.649. -/
def boundAt (G : Setting) (S : Finset G.Party) (A : Adversary G) (Qh : ℕ) (c : ℝ) : ℝ := ε₀ G A Qh +
  (εA + ε₁ G Qh + 1.001 * (ε₂ G Qh + 1.649 * (ε₃ G + advKey S A + advTarget S A) ^ (127 / 128 : ℝ)) ^ (1 - 1 / 2 ^ 14 : ℝ)) / c ^ 3
/-- **Theorem 1 at 3 of 5**, with `π` and with the proved rate of nine in ten. -/
def AtThreeOfFive : Prop := ∀ κ C qc qs, let G := threeOfFive κ C qc qs
  ∀ (S : Finset G.Party) (A : Adversary G) (Qh : ℕ), Capped G S A Qh →
    (game G).chance A ≤ boundAt G S A Qh stock3of5.π ∧ (game G).chance A ≤ boundAt G S A Qh (9 / 10)
/-- With all advantages and the KEM's failure rate at most `2^-128`, `2^68` Commits and `2^96` calls, the chance is under
`2^-123`. Ten of the 21 units pay for the KEM, twice for each honest party. Beyond about `2^98` calls, guessing a challenge
alone passes `2^-128`. -/
def WithNumbers : Prop := ∀ κ C qc qs, let G := threeOfFive κ C qc qs
  ∀ (S : Finset G.Party) (A : Adversary G) (Qh : ℕ), Capped G S A Qh → qc ≤ 2 ^ 68 → Qh ≤ 2 ^ 96 →
    (∀ j ∉ C, advCpa A j ≤ 1 / 2 ^ 128) → κ.fails ≤ 1 / 2 ^ 128 → advKey S A ≤ 1 / 2 ^ 128 → advTarget S A ≤ 1 / 2 ^ 128 →
    (game G).chance A ≤ 21 / 2 ^ 128
end AllLive
