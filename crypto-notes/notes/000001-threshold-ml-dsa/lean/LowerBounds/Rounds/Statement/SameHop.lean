import LowerBounds.Rounds.Statement.Network
/-! # One signature in the same hop as the last votes

A view of a consensus protocol such as Simplex runs on the network of `Statement/Network`. The leader is the coordinator
and proposes at tick 0, parties cast their first votes at tick 1 and their last votes at tick 2, and a certificate *in
the same hop* leaves some party at tick 3, as the last votes arrive. The certificate is one signature. Its point `w` names
its key, and `own k w` is the set of the key's *owners*, of whom there must be at least `n - f`. The key needs every owner:
the omitted-query forgers that hold all parties but one owner seldom win under a key of that owner. Up to `f` parties fall
silent, some from tick 1 and some from tick 2. The bound counts the hash queries of the busiest party in a view. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

/-- The format cut down to the points whose key `h` owns. -/
def Format.owned {n : ℕ} {W Y C Z : Type} (F : Format W Y C Z) (own : W → Finset (Fin n)) (h : Fin n) :
    Format W Y C Z := ⟨F.chal, fun c z => (F.commit c z).filter fun w => h ∈ own w⟩

/-- The parties `B₀` are silent from tick 1, and the parties `B₁` from tick 2. -/
def Speaks {n : ℕ} (B₀ B₁ : Finset (Fin n)) (r : ℕ) (h : Fin n) : Prop := ¬(h ∈ B₀ ∧ 1 ≤ r) ∧ ¬(h ∈ B₁ ∧ 2 ≤ r)

namespace Network
variable {n : ℕ} {Ω Key St Msg M W Y C Z : Type} (N : Network n Ω Key St Msg M W Y C Z)
  (own : Key → W → Finset (Fin n)) (f : ℕ) (μ : M)

/-- The view up to the output of party `a` at tick 3. Steps of other parties at tick 3 cannot reach it, and are left out. -/
def hop (ω : Ω) (B₀ B₁ : Finset (Fin n)) (a : Fin n) : Tree (Fin n) W Y (Option (Y × Z)) :=
  (N.upTo μ (fun r h => Speaks B₀ B₁ r h ∧ (r ≤ 2 ∨ h = a)) (N.init ω) 4).map fun x => N.out (x.st a)
/-- Party `a` is not silent, and outputs a certificate at the point `w` under a key with at least `n - f` owners. -/
def Forms (B₀ B₁ : Finset (Fin n)) (ω : Ω) (R : W → Y) (a : Fin n) (w : W) : Prop :=
  a ∉ B₀ ∧ a ∉ B₁ ∧ (N.fmt (N.key ω)).Lands R ((N.hop μ ω B₀ B₁ a).run R) w ∧ n ≤ (own (N.key ω) w).card + f
/-- Each party makes at most `K` queries up to tick 2, whoever is silent from tick 1. -/
def Busiest (K : ℕ) : Prop :=
  ∀ ω R B₀ h, ((N.upTo μ (Speaks B₀ ∅) (N.init ω) 3).tr R).countP (·.2 = h) ≤ K
/-- The chances of the omitted-query forgers that hold all parties but `h` to win under a key that `h` owns, summed over
the guesses `0, .., q`. -/
def bypass [Fintype Ω] [Fintype W] [Fintype Y] (q : ℕ) (B₀ B₁ : Finset (Fin n)) (a h : Fin n) : ℝ :=
  ∑ t ∈ range (q + 1), pr fun x : Ω × (W → Y) × (W → Y) =>
    ((N.fmt (N.key x.1)).owned (own (N.key x.1)) h).Valid x.2.2
      (redirect (· = h) x.2.1 x.2.2 t (N.hop μ x.1 B₀ B₁ a))
end Network

/-- The chance of a certificate that each query of the busiest party can buy, with `j₀` and `j₁` silent parties. -/
def hopRate (n f j₀ j₁ : ℕ) : ℝ :=
  n * f.choose j₀ / (n - 1).choose j₀ +
    (n - j₀ : ℕ) * (f - j₀).choose j₁ / ((n - f - 1 : ℕ) * (n - j₀).choose j₁)

/-- **Same hop.** Let a uniform set of `j₀` parties other than the leader be silent from tick 1, and a uniform set of `j₁`
others from tick 2. If each party makes at most `K` queries and each omitted-query forger wins with summed chance at most
`η`, then a certificate forms in the same hop with chance at most $K \cdot \mathrm{hopRate} + n^2 \eta$. -/
def SameHop : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z : Type) [Fintype Ω] [Nonempty Ω] [Fintype W] [Fintype Y] [Nonempty Y]
    (N : Network n Ω Key St Msg M W Y C Z) (own : Key → W → Finset (Fin n)) (f j₀ j₁ K q : ℕ) (μ : M) (η : ℝ),
    j₀ + j₁ ≤ f → f + 1 < n → N.Busiest μ K → (∀ ω R B₀ B₁ a, ((N.hop μ ω B₀ B₁ a).tr R).length ≤ q) →
    0 ≤ η → (∀ B₀ B₁ a h, a ≠ h → N.bypass own μ q B₀ B₁ a h ≤ η) →
    (∑ B₀ ∈ powersetCard j₀ (univ.erase N.coord), ∑ B₁ ∈ powersetCard j₁ B₀ᶜ,
        pr fun x : Ω × (W → Y) => ∃ a w, N.Forms own f μ B₀ B₁ x.1 x.2 a w) /
      ((n - 1).choose j₀ * (n - j₀).choose j₁) ≤ K * hopRate n f j₀ j₁ + n ^ 2 * η

/-- **Surviving every split.** Fix the state and the row. If each split of silent parties leaves a certificate at a point
that all its owners but the assembler query, then one of two covering counts bounds `K` from below. The premise allows
no failure: one state and one row must serve all splits at once. -/
def EverySplit : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z : Type) [Fintype W] (N : Network n Ω Key St Msg M W Y C Z)
    (own : Key → W → Finset (Fin n)) (f j₀ j₁ K : ℕ) (μ : M) (ω : Ω) (R : W → Y), N.Busiest μ K →
    (∀ B₀ ∈ powersetCard j₀ (univ.erase N.coord), ∀ B₁ ∈ powersetCard j₁ B₀ᶜ, ∃ a w, N.Forms own f μ B₀ B₁ ω R a w ∧
      ∀ h ∈ own (N.key ω) w, h ≠ a → (w, h) ∈ (N.hop μ ω B₀ B₁ a).tr R) →
    (n - 1).choose j₀ ≤ n * K * f.choose j₀ ∨
      (n - f - 1) * (n - j₀).choose j₁ ≤ (n - j₀) * K * (f - j₀).choose j₁

/-- **The numbers.** With 100 parties and 23 + 10 silent, a query buys a chance below $2^{-39}$, and surviving every split
takes 940,280,060,940 queries (about $2^{39.77}$). With 25 parties and 6 + 2 silent, the figures are 1/82 and 144.
The counts of queries need a run that fails on none of the $2^{114.0}$ or $2^{24.5}$ splits. -/
def HopNumbers : Prop :=
  (hopRate 100 33 23 10 < 1 / 2 ^ 39 ∧ ∀ K : ℕ, Nat.choose 99 23 ≤ 100 * K * Nat.choose 33 23 ∨
    66 * Nat.choose 77 10 ≤ 77 * K * Nat.choose 10 10 → 940280060940 ≤ K) ∧
  (hopRate 25 8 6 2 < 1 / 82 ∧ ∀ K : ℕ, Nat.choose 24 6 ≤ 25 * K * Nat.choose 8 6 ∨
    16 * Nat.choose 19 2 ≤ 19 * K * Nat.choose 2 2 → 144 ≤ K)

end LowerBounds.Rounds
