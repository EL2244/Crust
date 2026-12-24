import LowerBounds.Reject.Gauss.Statement
/-! # Local nonces with checked inputs: attempts still grow as exp(T)

The model is that of `LowerBounds.Reject.Gauss`: `T` parties with Gaussian key parts and nonce pieces, any test after the
challenge, and a key-free proof with error `ε` for each accepted response. One condition is dropped. Corrupt parties
now have *checked inputs*: they must feed the test honest draws. A joint test can then let one party's luck cover
another's, and the bound `exp(K T^1.5 b₀)` fails. Every key-free proof covers honest play, so the bound below holds
whatever inputs are allowed, among them states that are fixed before the challenge.

* `LowerBound`: an attempt still passes with chance at most about `exp(-K T b₀)`, in closed form for any parameters.
* `AttemptsMldsa65`: with an opened commitment, at the reference widths, at `ε = 2^-64` and for key parts that an estimate calls hard, a pass takes at least 4 attempts at `T = 9`,
  7.5 at 13, 15 at 17 and 50,000 at 67.

The reason: take the `T` parties as one. The joint density of all responses on a pass hardly depends on any one key
part, so it hardly depends on all of them, and the errors add up to `T ε`. Each party's shift is about `b₀ √T` widths
of its piece long, and the `T` shifts stand at right angles, so the joint shift has length `T b₀`. -/
noncomputable section
namespace LowerBounds.Reject.Checked
open Real LowerBounds.Reject.Gauss

/-- How deep the proof reaches into the tail of a standard normal cut at `K`, when it uses inverse moments of order
`m`: about `K + 1/K` deviations. -/
def depth (m : ℕ) (K : ℝ) : ℝ := K * (1 + m / (K ^ 2 + m)) ^ (1 / m : ℝ)

/-- **The lower bound in closed form.** Let the proof be key-free with error `ε` under checked inputs. Take any order
`m ≥ 2`, any cut `K > 0` with `x = gain (T ε) K < 1`, and any `κ ≤ 2 m` up to `depth m K · √discount · T b₀`. An attempt
then passes with chance at most `e^(-κ) / (1 - x)²`. The discount is `∏_r (1 - 2 m τ w_r / (n T))^(w_r)`. -/
def LowerBound : Prop :=
  ∀ (T R n : ℕ) (D : Type) (M : Model T R n D) (τ ε b₀ K κ : ℝ) (w : Fin R → ℝ) (m : ℕ),
    M.TestOk → M.PiecesOk → 0 < τ → M.ChallengesOk τ → 2 ≤ m → Weights (n * T) (m * τ) w → M.Wide τ w b₀ → 0 < ε →
    M.KeyFreeChecked ε → 0 < K → gain (T * ε) K < 1 → 0 ≤ κ → κ ≤ 2 * m →
    κ ≤ depth m K * √(discount (n * T) (m * τ) w) * T * b₀ →
    M.passHonest ≤ ENNReal.ofReal (exp (-κ) / (1 - gain (T * ε) K) ^ 2)

/-- **ML-DSA-65's numbers**, with an opened commitment, the reference widths and key parts that an estimate calls as hard as an ML-DSA-65 key. Under a key-free proof with error
`2^-64` and checked inputs, an attempt passes with chance at most 1/4 at 9 parties, 2/15 at 13, 1/15 at 17 and 1/50,000 at 67. -/
def AttemptsMldsa65 : Prop :=
  ∀ D : Type, (∀ M : Model 9 11 256 D, Mldsa65 M → M.KeyFreeChecked (1 / 2 ^ 64) → M.passHonest ≤ 1 / 4) ∧
    (∀ M : Model 13 11 256 D, Mldsa65 M → M.KeyFreeChecked (1 / 2 ^ 64) → M.passHonest ≤ 2 / 15) ∧
    (∀ M : Model 17 11 256 D, Mldsa65 M → M.KeyFreeChecked (1 / 2 ^ 64) → M.passHonest ≤ 1 / 15) ∧
    (∀ M : Model 67 11 256 D, Mldsa65 M → M.KeyFreeChecked (1 / 2 ^ 64) → M.passHonest ≤ 1 / 50000)

end LowerBounds.Reject.Checked
