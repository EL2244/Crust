import Ml87.Glaze.Game.Statement.Signing
-- A copy of `Glaze.Game.Statement.SigningParts` at the constants of ML-DSA-87.
/-! # Glaze: two tests of Combine in numbers

Combine tests the norm of the response, the range of each hint and the number of hints. Under the printed rules the first two are bounded
here. So the format share of `Statement/Signing` rests on one measured number for each key and set, the *hint share* `h`: steering finds a challenge and at most
75 hints are set. The simulation of that file gives 0.99 at 5 of 5 to 0.71 at 17 of 25 on the wider key. There the deviation over keys is 0.016, and the least of 200 keys
has 0.66. No claim bounds `h` from below. It also bounds the rate from above.
Under the printed rules, with a rotation near Haar and for all but `2⁻²⁴ + R/2³⁰` of the keys, the rate of an attempt in units of
`e^(-Λ)` thus lies between `0.969 (1 - long) h - 0.013` and `0.97 h + 0.014`. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.KeyOnly JointTest Classical Real
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting}

/-- The experiment of `formatShare`, where only the number of hints is tested. -/
def hintShare (S : Finset (Party Γ.ρ)) (k : Public) (d : Deal Γ.ρ) : ℝ :=
  (mean (indep fun _ : S => inside) fun w => mean (freshly (Γ.rules #S) k (∑ i, cells (w i))) fun p => p.elim 0 fun p =>
    mean (around (√(Γ.row #S).T' * (Γ.row #S).dev.1, √(Γ.row #S).T' * (Γ.row #S).dev.2) (-shifted p.c ((Γ.ρ.D : ℝ)⁻¹ • real (∑ i ∈ S, Γ.Δ.rest d S i)))) fun y =>
      ind (#{i | highBits (k.1.2.app (modq p.offset) + ∑ i, w i + modq (scale p.c (low k.2 - d.secret.2) - y.2)) i ≠ p.high i} ≤ 75)).toReal
/-- A bound on the expected number of coefficients of `z` that reach the bound of the verifier. It reads the first deviation alone. It is 0.002 at 105,000, 0.004 up to
110,000, 0.007 at 112,500, 0.01 at 115,000 and 0.025 at 120,000, where a centred normal response gives 0.0011, 0.0034, 0.0057, 0.0093 and 0.0225. -/
def Row.long (ρ : Row) : ℝ :=
  if ρ.dev₁ ≤ 105000 then 0.002 else if ρ.dev₁ ≤ 110000 then 0.004 else if ρ.dev₁ ≤ 112500 then 0.007 else if ρ.dev₁ ≤ 115000 then 0.01 else 0.025
/-- **The norm and the range of the hints cost at most the share `long` and 0.002**, for all listed sets and all but `R/2³⁰` of the keys. The bound is void
at `h ≤ 0.002`. For all rules and keys the format share is at most the hint share. -/
def NormAndRange : Prop := (∀ (Γ : Setting) r, Γ.ρ ∈ rows → Γ.Δ.OnRows → Γ.rules = Γ.Δ.steering → Γ.Δ.Sound r →
  mean (signingKey Γ) (fun x => ind (∃ S, #S = (Γ.row #S).T' ∧ Γ.Δ.listed S ∧ formatShare S x.1 x.2 < (1 - (Γ.row #S).long) * hintShare S x.1 x.2 - 0.002)) ≤
    .ofReal (r * 2⁻¹ ^ 30)) ∧ ∀ (Γ : Setting) (S : Finset (Party Γ.ρ)) k d, formatShare S k d ≤ hintShare S k d
/-- **The figure from the hint share.** It must reach `0.602/(1 - long)`, which is at most 0.62. On the least row this lies 5.7 deviations under the simulated mean, and the least
simulated key has 0.66. No claim gives an `ε` below one. -/
def HintFigure : Prop := ∀ (Γ : Setting) (J : Job Γ) r (ε : ℝ), Γ.ρ ∈ rows → Γ.Δ.OnRows → Γ.rules = Γ.Δ.steering → Γ.Δ.Sound r → #J.S = (Γ.row #J.S).T' →
  Γ.Δ.listed J.S → (Γ.row #J.S).K ≤ Γ.ρ.K → 0 ≤ ε → mean (signingKey Γ) (fun x => ind ((1 - (Γ.row #J.S).long) * hintShare J.S x.1 x.2 < 0.602)) ≤ .ofReal ε →
  J.misses ≤ ε + r * 2⁻¹ ^ 30 + 0.62 ^ J.B + 2⁻¹ ^ 23
/-- **One attempt signs with a chance of at most `e^(-Λ) (0.97 h + 0.014)`** for the hint share `h`, on a random oracle and for all rules. -/
def SignRateAbove : Prop := ∀ (Γ : Setting) r S (a : Rho × Mat) d mu, Γ.ρ ∈ rows → Γ.Δ.OnRows → Γ.R.NearHaar → Γ.Δ.Sound r → #S = (Γ.row #S).T' → Γ.Δ.listed S →
  Steady a.2 → Γ.Δ.pass d → let k : Public := (a, image a.2 d.secret)
  (world Γ).env.Pr ((·.2.join ≠ none) <$> plainAttempt S k d mu) ≤ exp (-((Γ.row #S).level / 1000)) * (0.97 * hintShare S k d + 0.014)

end Glaze.Game
