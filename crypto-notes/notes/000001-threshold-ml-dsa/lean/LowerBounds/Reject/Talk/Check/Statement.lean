import LowerBounds.Reject.Talk.Statement
/-! # A check on the responses does not lower the price

A plain protocol may end with one check on the parties' responses, such as a norm bound on their sum. The attempt then
passes if the transcript passes and the responses to the challenge that it names meet the check. The check may be any
measurable set of tuples of responses, chosen from the data and the transcript.

* `LowerBound`: the bounds for plain protocols hold, with one challenge or with `J`. The proof must simulate, for each
  party in turn against all the others, the transcript and that party's response on the attempts that meet the check.
  So responses that fail the check may stay hidden, as when an ideal box runs the check on the responses alone. A
  fresh coin of such a box, of which no party holds a share, does not help (`Witness/Coin.lean`, for 17 parties).
* `AttemptsMldsa65`: so one attempt on fresh states passes with chance at most 1/66, 1/1,500 and 1/60,000 at 9, 13 and 17
  parties, at the reference widths.
* `LocalTests`: in the terms of `LowerBounds.Reject.Gauss`, local tests obey their bound with such a check too. The data
  are countable there.
* `ShownFirst`: if the responses are shown before the check, the proof simulates them on each passing transcript. Then
  any later event keeps the bound, whatever it reads. This is `Talk.ManyChallenges`, since the event only removes passes.
* `Transfer`: a proof for the protocol serves after the check, at the error times the ratio of the two pass rates.

The reason for `LowerBound`: an open set of tuples is a countable disjoint union of boxes, each of which restricts the
parties one by one, and a measurable set lies within an open set of nearly the same chance.

**What lies outside.** The limits of `LowerBounds.Reject.Talk` hold here too. The data are independent of the states, so the
check of `LowerBound` reads neither the public key nor the commitment. Of the checks in ML-DSA signing only the norm
bound on the response is of this kind. The bounds on the low bits and on `c t₀`, the count of hints and the verifier
are not, and whether a hidden check that reads the public key can beat the bound is open here. Some hidden check on
states and coins does beat it (`Witness/States.lean`). The transcript names its challenge before the check, so a second challenge
after a failed check is outside, and so is talk after the check. The widths stay premises and are tied to no check.
The claims do not show that the check's own failures multiply the count. -/
noncomputable section
namespace LowerBounds.Reject.Talk.Check
open MeasureTheory Real Function
open LowerBounds.Reject.Gauss (Vec State Weights level gain discount)
open scoped ENNReal

/-- A plain protocol followed by a check on the responses. -/
structure ThenCheck (T R n J : ℕ) (D Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace Ω]
    extends Plain T R n J D Ω Msg where
  /-- The tuples of responses that meet the check, given the data and the passing transcript. -/
  check : D → List Msg → Set (Fin T → Vec R n)

variable {T R n J : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω]

namespace ThenCheck
variable (P : ThenCheck T R n J D Ω Msg)

/-- The protocol meets `Plain.Ok`, and the check is measurable in the data and the responses. -/
def Ok : Prop := P.toPlain.Ok ∧ ∀ tr, MeasurableSet {p : D × (Fin T → Vec R n) | p.2 ∈ P.check p.1 tr}

/-- The transcript `tr` passes with challenge `k`, and the responses `y + c u` to this challenge meet the check. -/
def Passes (d : D) (x : Fin T → Hold R n Ω) (tr : List Msg) (k : Fin J) : Prop :=
  P.toPlain.Passes d x tr k ∧ (fun i => (x i).1.2 + P.gauss.mul (P.chal d k) (x i).1.1) ∈ P.check d tr

/-- The chance that an attempt passes. -/
def pass : ℝ≥0∞ := ∫⁻ d, P.play {x | ∃ tr k, P.Passes d x tr k} ∂P.data

/-- The chance, over `j`'s coins, of a pass with the transcript `tr`, when `j`'s state is `s` and the others hold `x`. -/
def chance (j : Fin T) (d : D) (x : Fin T → Hold R n Ω) (tr : List Msg) (k : Fin J) (s : State R n) : ℝ≥0∞ :=
  P.coins j {ω | P.Passes d (update x j (s, ω)) tr k}

/-- For each party in turn, against all the others, the proof simulates the transcript and that party's response on the
attempts that meet the check. The error is counted for each such attempt. -/
def KeyFree (ε : ℝ) : Prop := P.toSetting.KeyFree P.chance P.pass ε

end ThenCheck

/-- **A check on the responses does not lower the bound.** The premises and the bound are those of
`Talk.ManyChallenges`, and `J = 1` gives those of `Talk.LowerBound`. -/
def LowerBound : Prop :=
  ∀ (T R n J : ℕ) (D Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace Ω] [Countable Msg]
    (P : ThenCheck T R n J D Ω Msg) (τ ε b₀ K κ : ℝ) (w : Fin R → ℝ),
    P.Ok → P.gauss.PiecesOk → 0 < τ → P.ChallengesOk τ → Weights n τ w → P.gauss.Wide τ w b₀ → 0 < ε → P.KeyFree ε →
    0 < K → T * gain ε K < 1 → 0 ≤ κ → κ ≤ 2 → κ ≤ level K * √(discount n τ w * T) * b₀ →
    P.pass ≤ ENNReal.ofReal (J * ((exp (-κ) / (1 - gain ε K)) ^ T / (1 - T * gain ε K)))

/-- **ML-DSA-65's numbers.** With a check on the responses, an attempt still passes with chance at most 1/66 at 9
parties, 1/1,500 at 13 and 1/60,000 at 17, at an error of `2^-64`. -/
def AttemptsMldsa65 : Prop :=
  ∀ (D Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace Ω] [Countable Msg],
    (∀ P : ThenCheck 9 11 256 1 D Ω Msg, P.Ok → Mldsa65 P.toSetting → P.KeyFree (1 / 2 ^ 64) → P.pass ≤ 1 / 66) ∧
    (∀ P : ThenCheck 13 11 256 1 D Ω Msg, P.Ok → Mldsa65 P.toSetting → P.KeyFree (1 / 2 ^ 64) → P.pass ≤ 1 / 1500) ∧
    (∀ P : ThenCheck 17 11 256 1 D Ω Msg, P.Ok → Mldsa65 P.toSetting → P.KeyFree (1 / 2 ^ 64) → P.pass ≤ 1 / 60000)

/-- A local test followed by a check, in the model of `LowerBounds.Reject.Gauss`: each party keeps or drops its state alone,
and the attempt passes if all keep theirs and the responses `y + c u` meet a check chosen from the data. -/
def LocalThenCheck {D : Type} (M : Gauss.Model T R n D) : Prop :=
  ∃ (keep : Fin T → D → State R n → ℝ) (check : D → Set (Fin T → Vec R n)),
    (∀ j d, Measurable (keep j d) ∧ ∀ s, 0 ≤ keep j d s ∧ keep j d s ≤ 1) ∧ (∀ d, MeasurableSet (check d)) ∧
      ∀ d x, M.acc d x = (check d).indicator (fun _ => ∏ j, keep j d (x j)) fun j => (x j).2 + M.mul d (x j).1

/-- **Local tests with a further check.** The bound of `Gauss.LocalTests` holds when a check on the responses follows. -/
def LocalTests : Prop :=
  ∀ (T R n : ℕ) (D : Type) (M : Gauss.Model T R n D) (τ ε b₀ K κ : ℝ) (w : Fin R → ℝ),
    LocalThenCheck M → M.PiecesOk → 0 < τ → M.ChallengesOk τ → Weights n τ w → M.Wide τ w b₀ → 0 < ε →
    M.KeyFreeChecked ε → 0 < K → T * gain ε K < 1 → 0 ≤ κ → κ ≤ 2 → κ ≤ level K * √(discount n τ w * T) * b₀ →
    M.passHonest ≤ ENNReal.ofReal ((exp (-κ) / (1 - gain ε K)) ^ T / (1 - T * gain ε K))

/-- **Responses shown first.** If the proof covers each passing transcript, any further event `E` keeps the bound. It may
read the states and need not be measurable. -/
def ShownFirst : Prop :=
  ∀ (T R n J : ℕ) (D Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace Ω] [Countable Msg]
    (P : Plain T R n J D Ω Msg) (E : D → (Fin T → Hold R n Ω) → List Msg → Fin J → Prop) (τ ε b₀ K κ : ℝ) (w : Fin R → ℝ),
    P.Ok → P.gauss.PiecesOk → 0 < τ → P.ChallengesOk τ → Weights n τ w → P.gauss.Wide τ w b₀ → 0 < ε → P.KeyFree ε →
    0 < K → T * gain ε K < 1 → 0 ≤ κ → κ ≤ 2 → κ ≤ level K * √(discount n τ w * T) * b₀ →
    ∫⁻ d, P.play {x | ∃ tr k, P.Passes d x tr k ∧ E d x tr k} ∂P.data ≤
      ENNReal.ofReal (J * ((exp (-κ) / (1 - gain ε K)) ^ T / (1 - T * gain ε K)))

/-- **A proof for the protocol serves after the check**, at an error `ε` with `ε₀ p₀ ≤ ε p`, where `p₀` and `p` are the
chances of a pass before and after the check. -/
def Transfer : Prop :=
  ∀ (T R n J : ℕ) (D Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace Ω] (P : ThenCheck T R n J D Ω Msg) (ε₀ ε : ℝ),
    P.Ok → P.toPlain.KeyFree ε₀ → ENNReal.ofReal ε₀ * P.toPlain.pass ≤ ENNReal.ofReal ε * P.pass → P.KeyFree ε

end LowerBounds.Reject.Talk.Check
