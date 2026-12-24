import Glaze.Finer.Game.Statement.Passing
import Glaze.Finer.Game.Statement.HonestWhole
-- A copy of `Glaze.Game.Statement.Signing` for cells of 11 bits and more signers.
/-! # Glaze: how many blocks a signature takes

The rate of the honest run has three factors: steering finds a challenge, the sum of the scores lies in the window, and Combine accepts the
response. `Statement/Passing` gives the second in numbers. This file joins the first and the third into one number for each key, the *format share*. It is
a lower bound on the chance of an experiment with no cosets, no scores and no rejection: uniform images, fresh challenges, the rules of steering, and
independent Gaussian noise. The claims bound the rate of an attempt from below, and the chance that `B` blocks give no signature from above, by this
share. `Statement/SigningParts` has the bound in the other direction.

**What stays measured.** No claim bounds the format share from below, and no number follows without it: the bounds on blocks are void at a share of 0.008 or less.
The share is at most the chance that one of 64 challenges is admissible (`Steers`), and the share of admissible challenges, measured as 0.196, is
proved to be at least 1/5400 only, as a count on uniform challenges (`JointTest/Statement/Share`). No claim here carries it to the share `fitShare` on uniform answers of the hash. The claims hold for all rules and all sound dealers. The measured figures belong to `Rules.spec T' dev₂` and to keys like those of the
printed deal. Tables 3b and 3e of proofs/glaze.md print no format pass. The simulation code/calc/variants/glaze_format_65_finer.py, run on these rows with 40 normal keys a row, gives
0.952 to 0.975 at 5 of 7, 0.796 and 0.946 at 13 of 19, and 0.741 and 0.915 at 17 of 25, each time with the lower value for the fewest signers. The code measures 0.79, 0.97, 0.75 and
0.92 on the last four, on two keys and 76 to 217 passes each, and it has no figure at 5 of 7 (benchmarks/designs/glaze.md). On the least row, 17 of 25 with 18 signers, 200 keys have the deviation
0.009 once the noise of their 200 attempts is taken out, and the least value with this noise is 0.71. So 0.6 lies about 16 deviations under the mean. That the share of keys
under 0.6 is tiny is extrapolated from this spread alone.

**Model.** Corrupt parties run the printed code, and one withheld reply stops each block. The random oracles start empty. The claims are on the three layers of
the honest run with exact draws, and none is on the engine, the code in fixed point or seeds. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Classical Real
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting}

/-- The share of the answers of the hash that give an admissible challenge. -/
def fitShare : ℝ := (mean (Common.unif Out) fun o => ind (Fit (sampleInBall o))).toReal
/-- Steer, where each call of the hash gets a fresh answer. -/
def freshly (R : Rules) (k : Public) (x : Pad 11) : PMF (Option Pick) := do
  let y ← Common.unif (Fin 64 → Out); let o ← Common.unif (Fin 64 → Out)
  pure ((R.pick k x fun j => sampleInBall (o j)).map fun j =>
    ⟨offsetVec (R.offset k x), R.high k x j, take 48 (y j), sampleInBall (o j)⟩)
/-- The tests of Combine on the hints that lead from `r` to `w₁`. -/
def Hinted (w₁ : High) (r : Common.Vec 6 Fq) : Prop :=
  let h : Common.Vec 6 Bool := fun i => highBits r i ≠ w₁ i
  (∀ i, useHint (h i) (r i) = w₁ i) ∧ Common.weight h ≤ 55
/-- For the sum `w` of the images and a pick, the summed nonce `y` has independent Gaussian coefficients around `-c x`, where `x` is the sum of the rests.
The first factor is the chance that the hints fit at `r = A U + w - y₂ + c (t₀ - s₂)`. The second is one less the expected number of coefficients of
`z = U + y₁ + c s₁` that reach the bound of the verifier, or zero. -/
def formatAt (S : Finset (Party Γ.ρ)) (k : Public) (d : Deal Γ.ρ) (w : Common.Vec 6 Fq) (p : Pick) : ℝ≥0∞ :=
  let n := around (√Γ.ρ.T' * Γ.ρ.dev.1, √Γ.ρ.T' * Γ.ρ.dev.2) (-shifted p.c ((Γ.ρ.D : ℝ)⁻¹ • real (∑ i ∈ S, Γ.Δ.rest d S i)))
  mean n (fun y => ind (Hinted p.high (k.1.2.app (modq p.offset) + w + modq (scale p.c (low k.2 - d.secret.2) - y.2)))) *
    (1 - mean n fun y => #{j | 524288 - 196 ≤ |(p.offset + y.1 + scale p.c d.secret.1) j|})
/-- **The format share** of a key and a signer set. -/
def formatShare (S : Finset (Party Γ.ρ)) (k : Public) (d : Deal Γ.ρ) : ℝ :=
  (mean (indep fun _ : S => inside) fun w =>
    mean (freshly Γ.rules k (∑ i, cells (w i))) fun p => p.elim 0 (formatAt S k d (∑ i, w i))).toReal
/-- The matrices that the claims cover. The cosets are even, and the image of a Gaussian pair is nearly uniform and independent of its coefficients at
one place of the first part and 100 places of the second, with at most 28 in one polynomial. -/
def Steady (A : Mat) : Prop := Smoothing.Even (2⁻¹ ^ 110) (√32 * 1183) 1183 A ∧
  ∀ (σ : ℝ × ℝ) (u : RealPair) (K : Finset (Fin (5 * 256))) (J : Finset (Fin (6 * 256))) (Φ : Pair → ℝ≥0∞) t, 115000 ≤ σ.1 → 240 ≤ σ.2 →
    #K ≤ 1 → (#J ≤ 100 ∧ ∀ r : Fin 6, #{i ∈ J | i.divNat = r} ≤ 28) →
    (∀ y y' : Pair, (∀ j ∈ K, y.1 j = y'.1 j) → (∀ i ∈ J, y.2 i = y'.2 i) → Φ y = Φ y') →
    let on := mean (around σ u) fun y => ind (image A y = t) * Φ y; let apart := Common.unif _ t * mean (around σ u) Φ
    on ≤ .ofReal (1 + 2⁻¹ ^ 14) * apart ∧ apart ≤ .ofReal (1 + 2⁻¹ ^ 14) * on
/-- The key that the dealer hands out, with its deal. -/
def signingKey (Γ : Setting) : PMF (Public × Deal Γ.ρ) := do
  let a ← Common.unif (Rho × Mat); let d ← given (deal Γ.ρ) Γ.Δ.pass; pure ((a, image a.2 d.secret), d)
/-- A lower bound on the chance that a block signs, for each unit of `φ - 0.008`. -/
def Row.gain (ρ : Row) : ℝ := 0.969 / 0.98 * (1 - (1 - 0.98 * exp (-(ρ.level / 1000))) ^ ρ.K)
/-- The bound on the chance that no block gives a signature under one key: `(1 - gain (φ - 0.008))^B` for the format share `φ`. -/
def Job.miss (J : Job Γ) (x : Public × Deal Γ.ρ) : ℝ≥0∞ := (1 - .ofReal (Γ.ρ.gain * (formatShare J.S x.1 x.2 - 0.008))) ^ J.B
/-- Its mean over keys, with `2⁻²³` for the matrices that are left out. -/
def Job.misses (J : Job Γ) : ℝ := (mean (signingKey Γ) J.miss).toReal + 2⁻¹ ^ 23

/-- **Steering finds a challenge** as often as one of 64 independent ones is admissible, on a random oracle, and the format share is no larger. -/
def Steers : Prop := ∀ (Γ : Setting) k, (∀ mu x,
    |(world Γ).env.Pr ((· ≠ none) <$> steered Γ.rules (world Γ).hash k mu x) - (1 - (1 - fitShare) ^ 64)| ≤ 2⁻¹ ^ 370) ∧
  ∀ (S : Finset (Party Γ.ρ)) d, formatShare S k d ≤ 1 - (1 - fitShare) ^ 64
/-- **All but `2⁻²⁴` of the matrices are steady.** -/
def MostSteady : Prop := mean (Common.unif Mat) (fun A => ind ¬ Steady A) ≤ 2⁻¹ ^ 24
/-- **One attempt signs with a chance of at least `e^(-Λ) (0.969 φ - 0.007)`**, on a random oracle. -/
def SignRate : Prop := ∀ (Γ : Setting) r S (a : Rho × Mat) d mu, Γ.ρ ∈ rows → Γ.R.NearHaar → Γ.Δ.Sound r → #S = Γ.ρ.T' → Γ.Δ.listed S →
  Steady a.2 → Γ.Δ.pass d → let k : Public := (a, image a.2 d.secret)
  exp (-(Γ.ρ.level / 1000)) * (0.969 * formatShare S k d - 0.007) ≤ (world Γ).env.Pr ((·.2.join ≠ none) <$> plainAttempt S k d mu)
/-- **`B` blocks under one key**, over the ideal check. For each set `P` of public keys, and so for each single one, the bound holds in the mean over the
deals with a key in `P`. -/
def BlocksUnder : Prop := ∀ (Γ : Setting) Qa Qs C (J : Job Γ) r (P : Public → Prop), Γ.ρ ∈ rows → Γ.R.NearHaar → Γ.Δ.Sound r → J.Fits Qa Qs →
  (mean (signingKey Γ) fun x => ind (P x.1 ∧ Steady x.1.1.2) * (1 - J.miss x - 2⁻¹ ^ 160)).toReal ≤ J.signs Qa Qs C P
/-- **`B` blocks in the mean over keys**, over the ideal check of scores. -/
def Blocks : Prop := ∀ (Γ : Setting) Qa Qs C (J : Job Γ) r, Γ.ρ ∈ rows → Γ.R.NearHaar → Γ.Δ.Sound r → J.Fits Qa Qs →
  1 - J.misses ≤ J.signs Qa Qs C
/-- **The same with the pool**, over ideal coins and an ideal board. -/
def Blocks₂ : Prop := ∀ (Γ : Setting) Qa Qs Qr C (J : Job Γ) last r, Γ.ρ ∈ rows → Γ.R.NearHaar → Γ.Δ.Sound r → J.Fits Qa Qs →
  Γ.ρ.T' ≤ Qr → last ∈ J.S → last ∉ C →
  1 - J.misses ≤ (model₂ Γ Qa Qs Qr).adv (world₂ Γ).env C (returns J.M fun ok _ => ok) (J.network₂ last)
/-- **The same with the pool and the argument**, over ideal coins. -/
def Blocks₃ : Prop := ∀ (Γ : Setting) Qa Qs Qr C (J : Job Γ) last r, Γ.ρ ∈ rows → Γ.R.NearHaar → Γ.Δ.Sound r → J.Fits Qa Qs →
  Γ.ρ.T' ≤ Qr → last ∈ J.S → last ∉ C → 1 - J.misses - 2⁻¹ ^ 340 ≤ J.signs₃ Qa Qs Qr C last
/-- **The figure.** The gain is at least 0.65. At a format share of 0.6 or more the bound for one key with its deal is at most `0.62^B`. If all but a share `ε` of the keys
reach 0.6, the bound in the mean is at most `ε + 0.62^B + 2⁻²³`, which is under `ε + 2⁻²¹` at 32 blocks. No claim gives an `ε` below one. -/
def BlockFigure : Prop := (∀ ρ ∈ rows, 0.65 ≤ ρ.gain) ∧ ∀ (Γ : Setting) (J : Job Γ), Γ.ρ ∈ rows →
  (∀ x, 0.6 ≤ formatShare J.S x.1 x.2 → J.miss x ≤ .ofReal (0.62 ^ J.B)) ∧ ∀ ε : ℝ, 0 ≤ ε →
    mean (signingKey Γ) (fun x => ind (formatShare J.S x.1 x.2 < 0.6)) ≤ .ofReal ε →
    J.misses ≤ ε + 0.62 ^ J.B + 2⁻¹ ^ 23 ∧ (32 ≤ J.B → J.misses ≤ ε + 2⁻¹ ^ 21)

end Glaze.Game
