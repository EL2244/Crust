import LowerBounds.Aggregate.Sets.Statement
/-! # A set that is chosen late is seldom completed

Let some coins choose one of the `K = |S|` sets, each with chance at most `p` whatever the other coins are, and let the
calls of the honest side in the session not depend on these coins. This is the case if the set is chosen after the last
call of the honest side. It is broader: key generation, the corrupt side and the combiner may know the set early, and
honest calls before the session are priced by the error term `q₀ / g`. If the honest side makes at most `h` calls in the
session, the chosen set is completed with probability at most `h p` and the error terms. The run needs to complete only
the chosen set, so the limits on calls do not grow with `K`.

A uniform choice has `p = 1 / K`. A skewed choice, such as the first votes to arrive, has a larger `p`, since the honest
side can serve the likeliest sets. The bound is void from `h = 1 / p` on, which is 735,471 calls at 17 of 25. -/
noncomputable section
namespace LowerBounds.Aggregate.Sets
open Classical Function Finset

/-- The calls of the honest side in the session. -/
def Combining.honestCalls {S M D W C G F : Type} (A : Combining S M D W C) (msg : G → M)
    (z : Coins A.Ω (S × M) D W C G F) : List (Bool × (D × W ⊕ S × M)) := ((A.run msg z).calls z.H z.μ).filter (·.1)

/-- **A late choice fails.** The map `e` splits the coins into those of the choice, in `X`, and the rest. The term
`K² / |D|` pays for two sets with one digest. -/
def Chosen : Prop :=
  ∀ {S M D W C G F Ω₀ X : Type} [Fintype S] [Fintype M] [Fintype D] [Fintype W] [Fintype C] [Fintype G] [Fintype F]
    [Fintype X] [Nonempty D] [Nonempty C] [Nonempty G] [Nonempty F] (A : Combining S M D W C) (msg : G → M) (pick : F → M)
    (q₀ Q q n h : ℕ) (ε p : ℝ) (e : A.Ω ≃ Ω₀ × X) (chosen : Ω₀ × X → S), Injective msg → Injective pick →
    A.Premises msg pick q₀ Q q n ε → (∀ ω₀ s, (Pr fun x => chosen (ω₀, x) = s) ≤ p) →
    (∀ z : Coins A.Ω (S × M) D W C G F, (A.honestCalls msg z).length ≤ h) →
    (∀ (z : Coins A.Ω (S × M) D W C G F) x,
      A.honestCalls msg { z with ω := e.symm ((e z.ω).1, x) } = A.honestCalls msg z) →
    (Pr fun z : Coins A.Ω (S × M) D W C G F => ∃ w, A.Completed msg z (chosen (e z.ω)) w) ≤
      h * p + Fintype.card S ^ 2 / Fintype.card D +
        error q₀ Q q n (Fintype.card G) (Fintype.card F) (Fintype.card D) ε

/-- At 67 of 100 a party lies in `C(99, 66)` quorums. With a uniform choice among them, `2^64` honest calls and digests of
64 bytes, the first two terms are below `2^-23`. -/
def ChosenNumbers : Prop :=
  ∀ h : ℕ, h ≤ 2 ^ 64 → (h : ℝ) / (99 : ℕ).choose 66 + ((99 : ℕ).choose 66 : ℝ) ^ 2 / 2 ^ 512 ≤ 1 / 2 ^ 23
end LowerBounds.Aggregate.Sets
