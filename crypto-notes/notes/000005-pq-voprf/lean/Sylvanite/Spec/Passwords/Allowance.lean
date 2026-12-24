import Sylvanite.Spec.Passwords.Common
/-! What the quota allows in an interval of time. -/
namespace Sylvanite.Pw

/-- Rates that refill, and times clear of the largest 64-bit word. -/
structure Window (r : Rate × Rate) (t₀ t₁ : ℕ) : Prop where
  le : t₀ ≤ t₁
  (e₁ : 0 < r.1.every) (e₂ : 0 < r.2.every)
  s₁ : t₁ + r.1.burst * r.1.every < 2 ^ 64 - 1
  s₂ : t₁ + r.2.burst * r.2.every < 2 ^ 64 - 1

/-- The most units that one name can spend in `[t₀, t₁]`: each unit is charged to both of its buckets. -/
def allowance (r : Rate × Rate) (t₀ t₁ : ℕ) : ℕ :=
  min (r.1.burst + (t₁ - t₀) / r.1.every) (r.2.burst + (t₁ - t₀) / r.2.every)

end Sylvanite.Pw
