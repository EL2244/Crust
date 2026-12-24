import LowerBounds.Reject.Checked.Statement
import LowerBounds.Reject.Discrete.Statement
/-! # Many challenges for one nonce, with Gaussian nonce pieces

A scheme may let one nonce meet `K` challenges and let the test choose, in secret, the one with which it passes. The
bounds of `LowerBounds.Reject.Gauss`, `LowerBounds.Reject.Checked` and `LowerBounds.Reject.Discrete` then hold for `p / K` at `K` times
the error, where `p` is the chance of a pass. So they count challenges in the place of attempts.

The model is `LowerBounds.Reject.Gauss.Model` with `K` challenge matrices under each value of the data, and a chance
`acc d x k` that the test passes with challenge `k`. The model at one challenge, `one k`, is a model of
`LowerBounds.Reject.Gauss`. A pass shows the index of its challenge and each party's response under that challenge, so the
error of a proof is the sum over the challenges of the errors of its simulations. The claims do not need the chances
`acc d x k` to sum to at most 1. If they sum to more, `p` is the mean number of passes.

* `LowerBound`: under free inputs, the bound of `Gauss.LowerBound` at the error `K ε` holds for `p / K`.
* `AttemptsMldsa65`: with 256 challenges for each nonce, at ML-DSA-65's reference widths and an error of `2^-64`, a pass
  takes at least 45 challenges at `T = 9`, 790 at 13 and 22,000 at 17.
* `OneChallengeChecked`: under checked inputs, some single challenge passes at rate `p / K` or more and is key-free
  within `K ε`. So each bound under honest play carries over, and `CheckedBound` is that of `Checked.LowerBound`. At
  256 challenges and `T ≤ 17` this bound exceeds 1, so for checked inputs no lower bound on attempts follows there.
* `Integers.LowerBound` and `Integers.TiltBound`: the two bounds of `LowerBounds.Reject.Discrete`, in the same way.

The reason, under free inputs: let `R j` be the best chance of a pass with any one challenge when the first `j` parties
feed states of their choice. Such a play passes with chance at most `K R j` in all, so each challenge errs by at most
`K ε R j`, and the chain over the parties runs on `R`.

What lies outside, as in the models of one challenge. The data hold the `K` challenges and are independent of the
parties' states, so they hold neither the commitment nor the public key, and the simulations read neither. The choice
is part of the test, so it may read the states. The model has no verifier, and widths are premises. A pass shows one
response of each party. What several responses on one nonce show together is not measured, nor what it costs to keep
the choice secret, which a test needs in order to gain (`Witness/Signs.lean`). Each party offers one nonce piece to all
`K` challenges, so several pieces of a party crossed into challenges are covered only by `Many.ManyFreeInputs`. -/
noncomputable section
namespace LowerBounds.Reject.Many.Gauss
open Real Common
open LowerBounds.Reject.Gauss (State Strategy honest Weights level gain discount Mldsa65)
open scoped ENNReal

/-- The Gaussian model when each nonce meets `K` challenges. -/
structure MModel (T R n K : ℕ) (D : Type) where
  /-- The distribution of the public data, which hold the challenges. -/
  data : PMF D
  /-- Challenge `k` under the data `d`, as a matrix that acts on each polynomial. -/
  chal : D → Fin K → Matrix (Fin n) (Fin n) ℝ
  /-- The nonce's width on polynomial `r`. -/
  width : Fin R → ℝ
  /-- Party `j`'s share of the nonce's variance on polynomial `r`. -/
  share : Fin T → Fin R → ℝ
  /-- The deviation of party `j`'s key part on polynomial `r`. -/
  spread : Fin T → Fin R → ℝ
  /-- The chance that the test passes with challenge `k`, given the data and the states that the parties feed it. -/
  acc : D → (Fin T → State R n) → Fin K → ℝ

variable {T R n K : ℕ} {D : Type}

namespace MModel
variable (M : MModel T R n K D)

/-- The model of one challenge: only passes with challenge `k` count. -/
def one (k : Fin K) : Reject.Gauss.Model T R n D where
  data := M.data
  chal d := M.chal d k
  width := M.width
  share := M.share
  spread := M.spread
  acc d x := M.acc d x k

/-- Free inputs. The condition reads only the parties' distributions, which all challenges share. -/
def Allowed (j : Fin T) (B : Strategy R n D) : Prop := ∀ k, (M.one k).Allowed j B

/-- The chance of a pass, with any challenge, when party `i` plays `B i`. A play reads the data, and not the choice. -/
def pass (B : Fin T → Strategy R n D) : ℝ≥0∞ := ∑ k, (M.one k).pass B

/-- The chance of a pass when all parties are honest. -/
def passHonest : ℝ≥0∞ := M.pass fun _ => honest

/-- A *key-free* proof with error `ε` for each accepted response, under free inputs. For each party `j` and each allowed
play in which `j` is honest, simulations `G k` of `j`'s response on a pass with challenge `k` err in all by at most `ε`
times the chance of a pass, counted for honest play or for the play at hand, whichever is larger. At `K = 1` this is
`Gauss.Model.KeyFree`. -/
def KeyFree (ε : ℝ) : Prop :=
  ∀ (j : Fin T) (B : Fin T → Strategy R n D), (∀ i, M.Allowed i (B i)) → B j = honest →
    ∃ G : Fin K → D → (Fin T → State R n) × Reject.Gauss.Vec R n → ℝ, (∀ k d, Measurable (G k d)) ∧
      ∑ k, (M.one k).simError j B (G k) ≤ ENNReal.ofReal ε * max M.passHonest (M.pass B)

/-- The same under *checked inputs*: the proof need only cover honest play. -/
def KeyFreeChecked (ε : ℝ) : Prop :=
  ∀ j : Fin T, ∃ G : Fin K → D → (Fin T → State R n) × Reject.Gauss.Vec R n → ℝ, (∀ k d, Measurable (G k d)) ∧
    ∑ k, (M.one k).simError j (fun _ => honest) (G k) ≤ ENNReal.ofReal ε * M.passHonest

end MModel

/-- **Free inputs.** Let the conditions of `Gauss.LowerBound` hold at every challenge, and let the proof be key-free with
error `ε` over choice and response. Then `p` is at most `K` times the bound of `Gauss.LowerBound` at the error `K ε`. -/
def LowerBound : Prop :=
  ∀ (T R n K : ℕ) (D : Type) (M : MModel T R n K D) (τ ε b₀ cut κ : ℝ) (w : Fin R → ℝ),
    (∀ k, (M.one k).TestOk ∧ (M.one k).PiecesOk ∧ (M.one k).ChallengesOk τ ∧ (M.one k).Wide τ w b₀) → 0 < τ →
    Weights n τ w → 0 < ε → M.KeyFree ε → 0 < cut → gain (K * ε) cut < 1 → 0 ≤ κ → κ ≤ 2 →
    κ ≤ level cut * √(discount n τ w * T) * b₀ →
    M.passHonest ≤ K * ENNReal.ofReal ((exp (-κ) / (1 - gain (K * ε) cut) ^ 2) ^ T)

/-- **ML-DSA-65's numbers with 256 challenges for each nonce**, with an opened commitment, the reference widths and hard
key parts. Under a key-free proof with error `2^-64` and free inputs, `p / 256` is at most 1/45 at 9 parties, 1/790 at 13
and 1/22,000 at 17. The first says nothing if the chances sum to at most 1, since 256/45 exceeds 1. The others ask for
at least 3 and 85 nonces, where one challenge for each nonce asks for 1,500 and 60,000. -/
def AttemptsMldsa65 : Prop :=
  ∀ D : Type,
    (∀ M : MModel 9 11 256 256 D, (∀ k, Mldsa65 (M.one k)) → M.KeyFree (1 / 2 ^ 64) → M.passHonest / 256 ≤ 1 / 45) ∧
    (∀ M : MModel 13 11 256 256 D, (∀ k, Mldsa65 (M.one k)) → M.KeyFree (1 / 2 ^ 64) → M.passHonest / 256 ≤ 1 / 790) ∧
    (∀ M : MModel 17 11 256 256 D, (∀ k, Mldsa65 (M.one k)) → M.KeyFree (1 / 2 ^ 64) → M.passHonest / 256 ≤ 1 / 22000)

/-- **Checked inputs: one challenge speaks for all.** Some challenge `k` passes with chance at least `p / K`, and its
model is key-free within `K ε` under honest play. -/
def OneChallengeChecked : Prop :=
  ∀ (T R n K : ℕ) (D : Type) (M : MModel T R n K D) (ε : ℝ), 0 < K → M.KeyFreeChecked ε →
    ∃ k, M.passHonest ≤ K * (M.one k).passHonest ∧ (M.one k).KeyFreeChecked (K * ε)

/-- **Checked inputs.** Let the conditions of `Checked.LowerBound` hold at every challenge, and let the proof be key-free
with error `ε` in honest play. Then `p` is at most `K` times the bound of `Checked.LowerBound` at the error `K ε`. -/
def CheckedBound : Prop :=
  ∀ (T R n K : ℕ) (D : Type) (M : MModel T R n K D) (τ ε b₀ cut κ : ℝ) (w : Fin R → ℝ) (m : ℕ),
    (∀ k, (M.one k).TestOk ∧ (M.one k).PiecesOk ∧ (M.one k).ChallengesOk τ ∧ (M.one k).Wide τ w b₀) → 0 < τ → 2 ≤ m →
    Weights (n * T) (m * τ) w → 0 < ε → M.KeyFreeChecked ε → 0 < cut → gain (T * (K * ε)) cut < 1 → 0 ≤ κ →
    κ ≤ 2 * m → κ ≤ Checked.depth m cut * √(discount (n * T) (m * τ) w) * T * b₀ →
    M.passHonest ≤ K * ENNReal.ofReal (exp (-κ) / (1 - gain (T * (K * ε)) cut) ^ 2)

/-! ## On the integers -/
namespace Integers

/-- The model of `LowerBounds.Reject.Discrete` when each nonce meets `K` challenges. -/
structure MModel (T R n K : ℕ) (D : Type) where
  /-- The distribution of the public data, which hold the challenges. -/
  data : PMF D
  /-- Challenge `k` under the data `d`, as an integer matrix that acts on each polynomial. -/
  chal : D → Fin K → Matrix (Fin n) (Fin n) ℤ
  /-- The nonce's width on polynomial `r`. -/
  width : Fin R → ℝ
  /-- The width of party `j`'s nonce piece on polynomial `r`. -/
  piece : Fin T → Fin R → ℝ
  /-- The distribution of each coefficient of party `j`'s key part on polynomial `r`. -/
  key : Fin T → Fin R → PMF ℤ
  /-- The chance that the test passes with challenge `k`, given the data and the states that the parties feed it. -/
  acc : D → (Fin T → Discrete.State R n) → Fin K → ℝ

namespace MModel
variable (M : MModel T R n K D)

/-- The model of one challenge: only passes with challenge `k` count. -/
def one (k : Fin K) : Discrete.Model T R n D where
  data := M.data
  chal d := M.chal d k
  width := M.width
  piece := M.piece
  key := M.key
  acc d x := M.acc d x k

/-- The chance of a pass, with any challenge, when party `i` plays `B i`. -/
def pass (B : Fin T → Discrete.Strategy R n D) : ℝ≥0∞ := ∑ k, (M.one k).pass B

/-- The chance of a pass when all parties are honest. -/
def passHonest : ℝ≥0∞ := M.pass fun _ => Discrete.honest

/-- A *key-free* proof with error `ε` for each accepted response, over choice and response, under free inputs. -/
def KeyFree (ε : ℝ) : Prop :=
  ∀ (j : Fin T) (B : Fin T → Discrete.Strategy R n D), (∀ i k, (M.one k).Allowed i (B i)) → B j = Discrete.honest →
    ∃ G : Fin K → D → (Fin T → Discrete.State R n) → Discrete.Vec R n → ℝ,
      ∑ k, (M.one k).simError j B (G k) ≤ ENNReal.ofReal ε * max M.passHonest (M.pass B)

end MModel

/-- **Discrete Gaussian key parts.** Under the conditions of `Discrete.LowerBound` at every challenge, `p` is at most `K`
times its bound at the error `K ε`. The term `extra` reads only the widths, so any challenge `k₀` gives it. -/
def LowerBound : Prop :=
  ∀ (T R n K : ℕ) (D : Type) (M : MModel T R n K D) (k₀ : Fin K) (ρ : Fin T → Fin R → ℝ) (τ σ lo ε b₀ cut κ : ℝ)
    (w : Fin R → ℝ),
    (∀ k, (M.one k).TestOk ∧ (M.one k).PiecesOk ∧ (M.one k).ChallengesOk τ ∧ (M.one k).Wide ρ τ σ lo w b₀) → 0 < τ →
    Weights n τ w → 0 < lo → 0 < ε → M.KeyFree ε → 1 / 2 ≤ σ → 2 * σ ^ 2 ≤ lo ^ 2 →
    (∀ r, 14 * T * σ ^ 2 * τ ^ 2 ≤ M.width r ^ 2) → Discrete.drift (R * n) σ lo < cut →
    Discrete.gain (K * ε) cut (R * n) σ < 1 → 0 ≤ κ → κ ≤ 3 / 2 →
    κ ≤ level cut * (1 - Discrete.drift (R * n) σ lo / cut) * √(discount n τ w * T) * b₀ →
    M.passHonest ≤ K * ENNReal.ofReal
      ((exp ((M.one k₀).extra τ σ - κ) / (1 - Discrete.gain (K * ε) cut (R * n) σ) ^ 2) ^ T)

/-- **Key parts that tilt well**, such as ML-DSA-65's own. Under the conditions of `Discrete.TiltBound` at every
challenge, `p` is at most `K` times its bound at the error `K ε`. The terms `shiftSq` and `keeps` read only the widths, so
any challenge `k₀` gives them. -/
def TiltBound : Prop :=
  ∀ (T R n K : ℕ) (D : Type) (M : MModel T R n K D) (k₀ : Fin K) (τ c ε b₀ l κ : ℝ) (ρ w : Fin R → ℝ),
    (∀ k, (M.one k).TestOk ∧ (M.one k).PiecesOk ∧ (M.one k).ChallengesOk τ) → 0 < τ →
    (∀ d k b, ∑ a, (M.chal d k a b : ℝ) ^ 2 ≤ τ) → Weights n τ w → (∀ r, 0 < w r) → (∀ r, 0 < ρ r) → 0 ≤ c →
    (∀ j r, Discrete.Tilt (M.key j r) (ρ r) c) → b₀ ^ 2 ≤ ∏ r, ((M.one k₀).shiftSq τ ρ r / w r) ^ w r →
    (∀ r, 57 * T * ρ r ^ 2 * τ ^ 2 ≤ M.width r ^ 2) → 0 < ε → M.KeyFree ε → 0 < l →
    √(K * ε) * (1 + exp (l ^ 2 / 2)) < 1 → 0 < κ → κ ≤ 2 / 3 → κ ≤ l * discount n τ w * √T * b₀ →
    M.passHonest ≤ K * ENNReal.ofReal
      (((M.one k₀).keeps τ c l κ ρ w / (1 - √(K * ε) * (1 + exp (l ^ 2 / 2))) ^ 2) ^ T)

end Integers

end LowerBounds.Reject.Many.Gauss
