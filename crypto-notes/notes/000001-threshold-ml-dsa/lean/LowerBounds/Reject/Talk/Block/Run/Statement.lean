import LowerBounds.Reject.Talk.Block.Statement
/-! # A run that stops at its first pass

The model is that of `LowerBounds.Reject.Talk.Block`, and the `J` attempts are numbered in an order that is fixed ahead. A pass
is the first release of responses. The proof simulates the whole run up to the pass, with restarts and all talk on
refused attempts, and errs by at most `ε` in all. This follows from an error of `ε` for each passing run. An error of `ε`
for each attempt is a weaker premise and gives smaller counts (computed outside Lean), or none if it leaves out the talk
on refused attempts. Write `B` for the bound of `Talk.LowerBound` and `x` for
`gain ε K`.

* `Within`: the run releases one of its first `m` attempts with chance at most `m (1 - T x) B + T x`. This is weak for small
  `m`, where the term `T x` leads.
* `MeanLength`: so its mean length is at least `(1 - T x) / (2 B)`, about half the count for one attempt, if `J B ≥ 1`.
* `Attempts17`: with an opened commitment, at the reference widths or narrower, for hard key parts and an error of
  `2^-64`, the mean length at 17 parties is at least 26,000, by the cut `K = 7.9`. With both widths free but fixed for the
  run, on fresh pieces and counting the verifier's refusals, it falls to 2,700 (computed outside Lean). We do not know whether a protocol gains the factor 2.

**What the length counts.** It is the number of the released attempt, so an attempt that the run skips counts, and a
run with no pass counts `J`. The counts therefore have content only for runs that mostly pass, and no claim states a
bound on the length given a pass. The length bounds neither pieces, bytes nor rounds. If messages choose the next attempt or the
pieces that are kept, it no longer counts the attempts tried. A run with no bound on its length lies outside the claims and is covered in
`proofs/lower-bounds/reject-talk.md`, on talk across attempts. The other limits of `LowerBounds.Reject.Talk.Block` hold here too. -/
noncomputable section
namespace LowerBounds.Reject.Talk.Block.Run
open MeasureTheory Real Finset
open LowerBounds.Reject.Gauss (Vec Weights level gain discount)
open scoped ENNReal

variable {T R n J M : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω]

/-- The chance that the run releases one of its first `m` attempts. -/
def within (P : Plain T R n J D Ω Msg) (m : ℕ) : ℝ≥0∞ :=
  ∫⁻ d, P.play {x | ∃ tr k, k.val < m ∧ P.Passes d x tr k} ∂P.data

/-- The mean number of attempts up to the released one, where a run with no pass counts `J`. It is the sum over `m` of the
chance to go beyond `m` attempts. -/
def length (P : Plain T R n J D Ω Msg) : ℝ≥0∞ := ∑ m ∈ range J, (1 - within P m)

/-- For each party in turn, the proof simulates the passing transcript and that party's released response, against all
the others, with error `ε` for the whole run. -/
def KeyFree (use : Fin T → Fin J → Fin M) (P : Plain T R n J D ((Fin M → Vec R n) × Ω) Msg) (ε : ℝ) : Prop :=
  P.toSetting.KeyFree (chance use P) 1 ε

/-- **A pass within `m` attempts.** -/
def Within : Prop :=
  ∀ (T R n J M : ℕ) (D Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace Ω] [Countable Msg]
    (P : Plain T R n J D ((Fin M → Vec R n) × Ω) Msg) (use : Fin T → Fin J → Fin M) (τ ε b₀ K κ : ℝ) (w : Fin R → ℝ),
    P.Ok → Pieces P → P.gauss.PiecesOk → 0 < τ → P.ChallengesOk τ → Weights n τ w → P.gauss.Wide τ w b₀ → 0 < ε →
    KeyFree use P ε → 0 < K → T * gain ε K < 1 → 0 ≤ κ → κ ≤ 2 → κ ≤ level K * √(discount n τ w * T) * b₀ →
    ∀ m : ℕ, within P m ≤ ENNReal.ofReal (m * (exp (-κ) / (1 - gain ε K)) ^ T + T * gain ε K)

/-- **The mean length of a run**, with `B` the bound for one attempt. -/
def MeanLength : Prop :=
  ∀ (T R n J M : ℕ) (D Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace Ω] [Countable Msg]
    (P : Plain T R n J D ((Fin M → Vec R n) × Ω) Msg) (use : Fin T → Fin J → Fin M) (τ ε b₀ K κ B : ℝ) (w : Fin R → ℝ),
    P.Ok → Pieces P → P.gauss.PiecesOk → 0 < τ → P.ChallengesOk τ → Weights n τ w → P.gauss.Wide τ w b₀ → 0 < ε →
    KeyFree use P ε → 0 < K → T * gain ε K < 1 → 0 ≤ κ → κ ≤ 2 → κ ≤ level K * √(discount n τ w * T) * b₀ →
    B = (exp (-κ) / (1 - gain ε K)) ^ T / (1 - T * gain ε K) → 1 ≤ J * B →
    ENNReal.ofReal ((1 - T * gain ε K) / (2 * B)) ≤ length P

/-- **ML-DSA-65's numbers** at 17 parties, for runs that may try 60,000 attempts or more. A run with no pass counts `J`. -/
def Attempts17 : Prop :=
  ∀ (J M : ℕ) (D Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace Ω] [Countable Msg]
    (P : Plain 17 11 256 J D ((Fin M → Vec 11 256) × Ω) Msg) (use : Fin 17 → Fin J → Fin M),
    P.Ok → Pieces P → Mldsa65 P.toSetting → KeyFree use P (1 / 2 ^ 64) → 60000 ≤ J → 26000 ≤ length P

end LowerBounds.Reject.Talk.Block.Run
