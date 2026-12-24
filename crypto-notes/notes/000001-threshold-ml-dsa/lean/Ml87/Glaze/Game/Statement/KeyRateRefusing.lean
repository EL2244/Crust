import Ml87.Glaze.Game.Statement.KeyRateJoined
-- A copy of `Glaze.Game.Statement.KeyRateRefusing` at the constants of ML-DSA-87.
/-! # Glaze: the rate of a dealer that refuses more than the key check

`Dealer.Keeps` asks a dealer to keep each deal whose rests are served. Section 5 of specs/glaze.md has the dealer refuse, whatever the key check gives,
a zero rest beside a share that is not zero, a long share and, on a row that recentres, a long `u₀`. Here a dealer may refuse any set of deals of
chance at most `2⁻¹⁰⁰`, at the factor `1 + 2⁻⁹⁸` on the bounds for `R`, and these three refusals are shown to fit. Section 5 also tests pair keys and own keys.
A `Deal` holds no such key and no dealer here reads one, so these tests have no form. -/
noncomputable section
namespace Glaze.Game
open Common Finset Classical
variable {ρ : Row}

/-- Some entry has the size `b` or more. -/
def Oversize (b : ℤ) (x : Pair) : Prop := (∃ k, b ≤ |x.1 k|) ∨ ∃ k, b ≤ |x.2 k|

namespace Dealer
variable (Δ : Dealer ρ)
/-- Three faults that the dealer of section 5 refuses beside the key check: the row recentres and an entry of `u₀` reaches `2³⁶`, or, for a member of a listed set, the rest is
zero and the share is not, or an entry of the share on the scale `D` reaches `2⁴⁰`. -/
def Faulty (d : Deal ρ) : Prop := (ρ.α₀ ≠ none ∧ Oversize (2 ^ 36) (d.estimate ∅)) ∨ ∃ S, #S = (Δ.row #S).T' ∧ Δ.listed S ∧ ∃ i ∈ S,
  (Δ.rest d S i = 0 ∧ (d.heldBy i).share S i ≠ 0) ∨ Oversize (2 ^ 40) ((d.heldBy i).share S i)
/-- The dealer that also refuses these deals. -/
def refusing : Dealer ρ := { Δ with pass d := Δ.pass d ∧ ¬ Δ.Faulty d }
/-- `Keeps`, outside a set of deals of chance at most `2⁻¹⁰⁰`. -/
def KeepsMost : Prop := (∀ S, Δ.cut S = (Δ.row #S).cut S) ∧ ∃ E : Set (Deal ρ), (deal ρ).toOuterMeasure E ≤ 2⁻¹ ^ 100 ∧ ∀ d ∉ E,
  (∀ S, let σ := Δ.row #S; #S = σ.T' → ∀ i ∈ S, ∃ a ∈ σ.rules, ∀ κ, σ.Rounds (Δ.rest d S i) a κ → σ.Clears (Δ.rest d S i) κ) → Δ.pass d
end Dealer

/-- **Faulty deals are rare**, for each dealer with the weights of the rows. -/
def FaultsRare : Prop := ∀ ρ ∈ rows, ∀ Δ : Dealer ρ, (∀ S, Δ.cut S = (Δ.row #S).cut S) → Δ.OnRows →
  (deal ρ).toOuterMeasure {d | Δ.Faulty d} ≤ 2⁻¹ ^ 100
/-- The named dealer `Δ₀ L` with the refusals keeps most deals and is sound, and each sound dealer that meets `sizes` and keeps most deals has `R ≤ r`
and the bound in print at `r`. -/
def MostAt (Δ₀ : (Finset (Party ρ) → Prop) → Dealer ρ) (sizes : Dealer ρ → Prop) (r : ℝ) : Prop :=
  (∀ L, let Δ := (Δ₀ L).refusing; Δ.KeepsMost ∧ sizes Δ ∧ ∃ R, Δ.Sound R) ∧
  ∀ Δ : Dealer ρ, Δ.KeepsMost → sizes Δ → (∀ R, Δ.Sound R → R ≤ r) ∧ Δ.AtRate r
/-- **With the refusals**, for one size and for all sizes of a key. -/
def RateRefusing : Prop := (∀ p ∈ rows.zip rates, MostAt (p.1.dealer ·) Dealer.OneSize ((1 + 2⁻¹ ^ 98) * p.2)) ∧
  ∀ p ∈ rows.zip keyRates, MostAt (p.1.familyDealer ·) Dealer.OnRows ((1 + 2⁻¹ ^ 98) * p.2)
/-- **A control.** On the rows that recentre, no dealer with the refusals meets `Keeps`. -/
def KeepsExcludes : Prop := ∀ ρ ∈ rows, ρ.α₀ ≠ none → ∀ Δ : Dealer ρ, Δ.OnRows → ¬ Δ.refusing.Keeps

end Glaze.Game
