import RimeCapped.Witness.ControlClaims
/-! # The callers of the controls against the party with all its rules -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function Common Row

/-- **With all rules these callers fail.** Against the party's own code, the seeds 0 pass (C3) or (C7) only if a seed is 0 or two digests meet. While
the top pad is uniform, w₁ is uniform. Two sessions give responses that differ by (c - c') s₁ only if two tokens or two fresh nonces meet, where ε bounds
the mass of each first part of a nonce. No claim bounds ε, a refusal also meets this clause, and the caller against one seed for both streams is not covered. -/
def Guarded : Prop := (∀ (ρ : Row) (D : Draws ρ) i gid msg msg' e j, ρ.T ≤ 256 → ρ.K ≤ 256 →
    (∀ I hi lo, odds D (answer D i) (steer D i gid e I hi lo) (fun v => pure (∃ u, v.state.sessions = [.refined u])) ≤ 1 / 2 ^ 360) ∧
    odds D (answer D i) (sessions D i .tops gid [msg] e j) (fun v => pure (v.state.flagged ≠ [])) ≤ 1 / 2 ^ 360 ∧
    ∀ ε : ℝ, 0 ≤ ε → (∀ A z, D.coins.toOuterMeasure {v | (D.nonce A v).map (·.1) = some z} ≤ .ofReal ε) →
      odds D (answer D i) (sessions D i .fresh gid [msg, msg'] e j) (fun v => pure (∃ z z' I I' c c', v.out = [some z, some z'] ∧
        v.state.books.charged = [(I', c'), (I, c)] ∧ z - z' = scale (c - c') (whole v.x).1)) ≤ 2 ^ 30 * ε + 1 / 2 ^ 340) ∧
  ∀ ρ : Row, (ρ.L : ℕ) ∣ 523776 → ∀ A e (I : Places ρ.m) (k : ρ.Index) p r, (fun p' => highs A e I (k - pad p p') r) <$> unif Top = unif _
end RimeCapped.Wit
