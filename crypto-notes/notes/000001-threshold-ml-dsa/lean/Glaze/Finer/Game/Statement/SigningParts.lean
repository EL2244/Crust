import Glaze.Finer.Game.Statement.Signing
-- A copy of `Glaze.Game.Statement.SigningParts` for cells of 11 bits and more signers.
/-! # Glaze: two tests of Combine in numbers

Combine tests the norm of the response, the range of each hint and the number of hints. Under the printed rules the first two are bounded
here. So the format share of `Statement/Signing` rests on one measured number for each key and set, the *hint share* `h`: steering finds a challenge and at most
55 hints are set. The simulation of that file gives 0.98 at 5 of 7 with 7 signers to 0.82 at 17 of 25 with 18 signers, where the least of 200 keys has 0.79.
No claim bounds `h` from below. It also bounds the rate from above. Under the printed rules, with a rotation near Haar and for all but `2⁻²⁴ + R/2³⁰` of the keys, the rate of an attempt in units of `e^(-Λ)` thus lies between
`0.969 (1 - long) h - 0.009` and `0.97 h + 0.011`. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.KeyOnly JointTest Classical Real
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting}

/-- The experiment of `formatShare`, where only the number of hints is tested. -/
def hintShare (S : Finset (Party Γ.ρ)) (k : Public) (d : Deal Γ.ρ) : ℝ :=
  (mean (indep fun _ : S => inside) fun w => mean (freshly Γ.rules k (∑ i, cells (w i))) fun p => p.elim 0 fun p =>
    mean (around (√Γ.ρ.T' * Γ.ρ.dev.1, √Γ.ρ.T' * Γ.ρ.dev.2) (-shifted p.c ((Γ.ρ.D : ℝ)⁻¹ • real (∑ i ∈ S, Γ.Δ.rest d S i)))) fun y =>
      ind (#{i | highBits (k.1.2.app (modq p.offset) + ∑ i, w i + modq (scale p.c (low k.2 - d.secret.2) - y.2)) i ≠ p.high i} ≤ 55)).toReal
/-- A bound on the expected number of coefficients of `z` that reach the bound of the verifier. It reads the first deviation alone. In the order of the rows it is 0.11, 0.08,
0.027, 0.018, 0.018, 0.012 and 0.008, where a centred normal response gives 0.098, 0.071, 0.024, 0.016, 0.016, 0.0105 and 0.0066. -/
def Row.long (ρ : Row) : ℝ :=
  if ρ.dev₁ ≤ 115000 then 0.008 else if ρ.dev₁ ≤ 117500 then 0.012 else if ρ.dev₁ ≤ 120000 then 0.018 else if ρ.dev₁ ≤ 122500 then 0.027
  else if ρ.dev₁ ≤ 130000 then 0.08 else 0.11
/-- **The norm and the range of the hints cost at most the share `long` and 0.002**, for all listed sets and all but `R/2³⁰` of the keys. The bound is void
at `h ≤ 0.002`. For all rules and keys the format share is at most the hint share. -/
def NormAndRange : Prop := (∀ (Γ : Setting) r, Γ.ρ ∈ rows → Γ.rules = .spec Γ.ρ.T' Γ.ρ.dev₂ → Γ.Δ.Sound r →
  mean (signingKey Γ) (fun x => ind (∃ S, #S = Γ.ρ.T' ∧ Γ.Δ.listed S ∧ formatShare S x.1 x.2 < (1 - Γ.ρ.long) * hintShare S x.1 x.2 - 0.002)) ≤
    .ofReal (r * 2⁻¹ ^ 30)) ∧ ∀ (Γ : Setting) (S : Finset (Party Γ.ρ)) k d, formatShare S k d ≤ hintShare S k d
/-- **The figure from the hint share.** It must reach `0.602/(1 - long)`, which is 0.61 at 5 of 7 and at most 0.68, at 17 of 25 with 18 signers,
where the least simulated key has 0.79. No claim gives an `ε` below one. -/
def HintFigure : Prop := ∀ (Γ : Setting) (J : Job Γ) r (ε : ℝ), Γ.ρ ∈ rows → Γ.rules = .spec Γ.ρ.T' Γ.ρ.dev₂ → Γ.Δ.Sound r → #J.S = Γ.ρ.T' →
  Γ.Δ.listed J.S → 0 ≤ ε → mean (signingKey Γ) (fun x => ind ((1 - Γ.ρ.long) * hintShare J.S x.1 x.2 < 0.602)) ≤ .ofReal ε →
  J.misses ≤ ε + r * 2⁻¹ ^ 30 + 0.62 ^ J.B + 2⁻¹ ^ 23
/-- **One attempt signs with a chance of at most `e^(-Λ) (0.97 h + 0.011)`** for the hint share `h`, on a random oracle and for all rules. -/
def SignRateAbove : Prop := ∀ (Γ : Setting) r S (a : Rho × Mat) d mu, Γ.ρ ∈ rows → Γ.R.NearHaar → Γ.Δ.Sound r → #S = Γ.ρ.T' → Γ.Δ.listed S →
  Steady a.2 → Γ.Δ.pass d → let k : Public := (a, image a.2 d.secret)
  (world Γ).env.Pr ((·.2.join ≠ none) <$> plainAttempt S k d mu) ≤ exp (-(Γ.ρ.level / 1000)) * (0.97 * hintShare S k d + 0.011)

end Glaze.Game
