import LowerBounds.Rounds.Statement.SameHop
/-! # Silence at the last votes alone

A uniform set of `j` parties falls silent from tick 2, while nobody is silent from tick 1. A certificate in the same hop
is one signature under a key that needs every owner, and here the key needs it in two ways. Each owner other than the
assembler must query the point, which the omitted-query forgers of `SameHop` price (`η`). And a silent party must not
own the key, which holds when the key needs a message that each owner sends at its last vote or later (`ε`). The owners
then answer the point before they can know who falls silent, so the point is one of a set fixed in the run with nobody
silent, and few silent sets avoid all the owners of such a point.

The event behind `ε` is a certificate that the other parties form by the protocol without what the silent parties send
from tick 2 on. It is no forgery, and no level bounds it. If all parties own the key, this event is the certificate itself and the claim adds
nothing. It speaks of families of keys with fewer owners (`Witness/Ring`). -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

/-- The chance of a certificate that each query of the busiest party can buy, with `j` parties silent from tick 2. -/
def lastRate (n f j : ℕ) : ℝ := n * f.choose j / ((n - f - 1 : ℕ) * n.choose j)

/-- **Silence at the last votes (Theorem 15).** Let a uniform set of `j` parties be silent from tick 2. Let each party make
at most `K` queries up to tick 2, let each omitted-query forger against one owner win with summed chance at most `η`, and
for each silent set let a certificate form under a key that a silent party owns with chance at most `ε`. Then a
certificate forms in the same hop with chance at most $K \cdot \mathrm{lastRate} + \varepsilon + n^2 \eta$. -/
def SameHopLast : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z : Type) [Fintype Ω] [Nonempty Ω] [Fintype W] [Fintype Y] [Nonempty Y]
    (N : Network n Ω Key St Msg M W Y C Z) (own : Key → W → Finset (Fin n)) (f j K q : ℕ) (μ : M) (η ε : ℝ),
    j ≤ f → f + 1 < n → N.Busiest μ K → (∀ ω R B₀ B₁ a, ((N.hop μ ω B₀ B₁ a).tr R).length ≤ q) →
    0 ≤ η → (∀ B₀ B₁ a h, a ≠ h → N.bypass own μ q B₀ B₁ a h ≤ η) →
    (∀ B₁ ∈ powersetCard j (univ : Finset (Fin n)), pr (fun x : Ω × (W → Y) =>
      ∃ a w, N.Forms own f μ ∅ B₁ x.1 x.2 a w ∧ ¬Disjoint (own (N.key x.1) w) B₁) ≤ ε) →
    (∑ B₁ ∈ powersetCard j (univ : Finset (Fin n)),
        pr fun x : Ω × (W → Y) => ∃ a w, N.Forms own f μ ∅ B₁ x.1 x.2 a w) / n.choose j ≤
      K * lastRate n f j + ε + n ^ 2 * η

/-- **Surviving every silent set at the last votes.** Fix the state and the row. If each set of `j` parties silent from
tick 2 leaves a certificate whose owners avoid the silent set and which all its owners but the assembler query, then the
busiest party makes at least $(n - f - 1) \binom{n}{j} / (n \binom{f}{j})$ queries. -/
def EverySilent : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z : Type) [Fintype W] (N : Network n Ω Key St Msg M W Y C Z)
    (own : Key → W → Finset (Fin n)) (f j K : ℕ) (μ : M) (ω : Ω) (R : W → Y), N.Busiest μ K →
    (∀ B₁ ∈ powersetCard j (univ : Finset (Fin n)), ∃ a w, N.Forms own f μ ∅ B₁ ω R a w ∧
      Disjoint (own (N.key ω) w) B₁ ∧ ∀ h ∈ own (N.key ω) w, h ≠ a → (w, h) ∈ (N.hop μ ω ∅ B₁ a).tr R) →
    (n - f - 1) * n.choose j ≤ n * K * f.choose j

end LowerBounds.Rounds
