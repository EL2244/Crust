import RimeCapped.Levers.Statement.Bound
import RimeCapped.Levers.Proof.BasicsGrid
import RimeCapped.Proof.Plan
/-! # Inner claims that several parts of the proof share -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Function MeasureTheory Real Common Levers.Row
open scoped ENNReal

theorem Fit.dvd {ρ : Row} {κ : Choice} (F : Fit ρ κ) : ρ.Divides := divides ((Dvd.intro _ rfl).trans F.sizes.2.2.2.1) F.sizes.2.2.2.2
/-- The centres of a slot that exists do not move. -/
def Source.Stable {ρ : Row} (S : Source ρ) : Prop := ∀ s ℓ j c,
  (∀ b : Books ρ, ℓ < b.next → S.centre (S.opened b s) ℓ j c = S.centre s ℓ j c) ∧
  (∀ ℓ' I c' z, S.centre (S.answered ℓ' I c' z s) ℓ j c = S.centre s ℓ j c) ∧ ∀ ℓ', S.centre (S.closed ℓ' s) ℓ j c = S.centre s ℓ j c
/-- The early and the late box on one source. -/
def EarlyLate : Prop := ∀ ρ κ, Fit ρ κ → ∀ A, Good ρ κ A → ∀ S : Source ρ, S.Stable → (S.e, S.N) ∈ [(0, ρ.Ns), (ρ.η, ρ.Ns')] →
  ∀ (p : Box.Player ρ Prop) T, let k := exp ((2 ^ 22 + 1) * ρ.Qa * (κ.e1 - 1))
    odds (Box.run false S A p) T ≤ k * (odds (Box.run true S A p) T + stopTerm ρ) ∧
    odds (Box.run true S A p) T ≤ k * odds (Box.run false S A p) T + stopTerm ρ
/-- The chance on a box with a copy is measurable in the copy and the tape. -/
def Measures : Prop := ∀ ρ κ, Fit ρ κ → ∀ early A φ (p : Box.Player ρ Prop) T,
  Measurable fun v : Centre × Tape ρ => law (Box.run early (copy ρ v.1 φ v.2) A p) T True
/-- The late box that knows x and the late box with a copy of x. -/
def LateCopy : Prop := ∀ ρ κ, Fit ρ κ → ∀ A, Good ρ κ A → ∀ (x φ : Centre) (p : Box.Player ρ Prop) T,
  let k := ENNReal.ofReal (exp (ρ.Qa * (κ.e1 - 1))); let known := law (Box.run false (own ρ x φ) A p) T True
  let copied := ∫⁻ ω, law (Box.run false (copy ρ (noisy ρ x ω.1) φ ω.2) A p) T True ∂standard.prod (tapes ρ)
  known ≤ k * copied ∧ copied ≤ k * known
end RimeCapped.Levers
