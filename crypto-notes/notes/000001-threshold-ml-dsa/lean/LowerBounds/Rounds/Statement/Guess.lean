import LowerBounds.Rounds.Statement.Search
/-! # Short runs give a small omitted-query error

`OmittedQuery` bounds the chance that a session signs at a point that no honest party queries by the sum of the chances
of the `q + 1` forgers with a guess. A scheme of level `λ` bounds each of these: a forger with at most `Q` calls wins with
chance at most `Q / 2^λ`. The sum is then at most `(q + 1) Q / 2^λ`, which is below `2^-11` at level 192 for runs of at most
`2^90` calls. In general it says nothing once `q` and `Q` near `2^(λ/2)`. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

/-- **The sum of the guesses.** If each of `q + 1` chances is at most `Q / 2^λ`, their sum is at most `(q + 1) Q / 2^λ`. -/
def GuessSum : Prop :=
  ∀ (q Q lam : ℕ) (ε : ℕ → ℝ), (∀ t ≤ q, ε t * 2 ^ lam ≤ Q) → ∑ t ∈ range (q + 1), ε t ≤ (q + 1) * Q / 2 ^ lam

/-- **Omitted query at a level.** Let the corrupt parties make at most `q` queries, and let each forger with a guess win with
chance at most `Q / 2^λ`. A scheme of level `λ` gives this when `Q` bounds the calls of a whole run, which the row model
leaves as a free number (`OneOracle65` counts them). Then the session signs at a point that no honest
party queries with chance at most `(q + 1) Q / 2^λ`. -/
def OmittedLevel : Prop :=
  ∀ (L W Y C Z : Type) [Fintype W] [Fintype Y] [Nonempty Y] (F : Format W Y C Z) (hon : L → Prop)
    (P : Tree L W Y (Option (Y × Z))) (q Q lam : ℕ), (∀ R, (P.tr R).countP (fun e => ¬hon e.2) ≤ q) →
    (∀ t ≤ q, pr (fun x : (W → Y) × (W → Y) => F.Valid x.2 (redirect hon x.1 x.2 t P)) * 2 ^ lam ≤ Q) →
    pr (fun R : W → Y => ∃ w, F.Lands R (P.run R) w ∧ ∀ l, hon l → (w, l) ∉ P.tr R) ≤ (q + 1) * Q / 2 ^ lam

/-- **Runs of `2^90` calls at level 192.** Then the error of the omitted query is below `2^-11`. -/
def Guess90 : Prop := ∀ q Q : ℕ, q ≤ 2 ^ 90 → Q ≤ 2 ^ 90 → ((q : ℝ) + 1) * Q / 2 ^ 192 < 1 / 2 ^ 11

end LowerBounds.Rounds
