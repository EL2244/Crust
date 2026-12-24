import RimeCapped.Levers.Statement.Any.Bound
/-! # Any T of N: inner claims that several parts of the proof share -/
noncomputable section
namespace RimeCapped.Levers.Any
open Classical Finset Function MeasureTheory Real Common Levers.Row
open scoped ENNReal

/-- The chance on a box with a copy is measurable in the copy and the tape. -/
def Measures : Prop := ∀ G κ ℓ, Fit G κ ℓ → ∀ early A φ (p : Box.Player G Prop) T,
  Measurable fun v : Centre × Tape G => law (Box.run early (copy G v.1 φ v.2) A p) T True
/-- The late box that knows x and the late box with a copy of x. -/
def LateCopy : Prop := ∀ G κ ℓ, Fit G κ ℓ → ∀ A, Good G.ρ κ A → ∀ (x φ : Centre) (p : Box.Player G Prop) T,
  let k := ENNReal.ofReal (exp (holders G * G.ρ.Qa * (κ.e1 - 1))); let known := law (Box.run false (own G x φ) A p) T True
  let copied := ∫⁻ ω, law (Box.run false (copy G (noisy (pooled G) x ω.1) φ ω.2) A p) T True ∂standard.prod (tapes G)
  known ≤ k * copied ∧ copied ≤ k * known
end RimeCapped.Levers.Any
