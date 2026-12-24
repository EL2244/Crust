import RimeCapped.Statement.Bound
import Common.Lattice
/-! # Inner claims that several parts of the proof share -/
noncomputable section
namespace RimeCapped
open Classical Finset Function MeasureTheory Real Common Row
open scoped ENNReal

/-- Hidden cells may be drawn late. Each call reads one cell. If post gives the law of each cell given the public state, and each step keeps
this reading, then the host with hidden cells and the host late on public states alone give one law of result and public state. -/
def Cells : Prop := ∀ (Q α τ ι β : Type) (R : Q → Type) [Fintype ι] (touch : Q → τ → ι)
  (kernel : (x : Q) → τ → β → PMF (R x × τ × β)) (late : (x : Q) → τ → PMF (R x × τ)) (post : τ → ι → PMF β) (Inv : τ → Prop),
  (∀ x t, Inv t → (post t (touch x t)).bind (kernel x t) =
    (late x t).bind fun r => (post r.2 (touch x t)).map fun b => (r.1, r.2, b)) →
  (∀ x t, Inv t → ∀ r ∈ (late x t).support, Inv r.2 ∧ ∀ i, i ≠ touch x t → post r.2 i = post t i) →
  ∀ (p : Prog Q R α) t, Inv t →
    ((indep (post t)).bind fun s => (lawWith (σ := τ × (ι → β)) (fun x u => (kernel x u.1 (u.2 (touch x u.1))).map fun r =>
      (r.1, r.2.1, update u.2 (touch x u.1) r.2.2)) p (t, s)).map fun r => (r.1, r.2.1)) = lawWith late p t

/-- The centres of a slot that exists do not move. -/
def Source.Stable {ρ : Row} (S : Source ρ) : Prop := ∀ s ℓ j c,
  (∀ b : Books ρ, ℓ < b.next → S.centre (S.opened b s) ℓ j c = S.centre s ℓ j c) ∧
  (∀ ℓ' I c' z, S.centre (S.answered ℓ' I c' z s) ℓ j c = S.centre s ℓ j c) ∧ ∀ ℓ', S.centre (S.closed ℓ' s) ℓ j c = S.centre s ℓ j c
/-- The early and the late box on one source. -/
def EarlyLate : Prop := ∀ ρ κ, Fit ρ κ → ∀ A, Good ρ κ A → ∀ S : Source ρ, S.Stable → (S.e, S.N) ∈ [(0, ρ.NA), (ρ.η, ρ.NA')] →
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
end RimeCapped
