import LowerBounds.Reject.Talk.Statement
/-! # A block of attempts with talk across them

The parties may run `J` attempts side by side on one key, talk across them in a plain protocol, and release the
responses of one attempt. Each party draws `M` nonce pieces, and attempt `k` takes the piece `use j k` of party `j` and
the challenge `k`. The usual block has fresh pieces for each attempt (`M = J` and `use j k = k`), and attempts may also
share pieces or challenges.

* `LowerBound`: the block passes with chance at most `J` times the bound of `Talk.LowerBound`.
* `AttemptsMldsa65`: so with an opened commitment, at the reference widths or narrower, for hard key parts and an error
  of `2^-64`, it passes with chance at most `J / 66`, `J / 1,500` and `J / 60,000` at 9, 13 and 17 parties. This says
  nothing once `J` passes the count.

**What `J` counts.** It counts the pairs of a challenge and a choice of pieces that a passing transcript can name. So
`J / p` is at least the count for one attempt. The claims bound neither the pieces drawn nor the bytes sent, since
attempts may share pieces: two pieces for each party allow `2^T` attempts. Nor do they give the mean length of a run
that stops at its first pass, which `LowerBounds.Reject.Talk.Block.Run` treats.

**What the error covers.** The error is `ε` for each passing block, and the simulation covers all talk of the block,
that on the attempts not released too. An error of `ε` for each attempt is a weaker premise. Responses to the other
attempts enter only outside Lean, rounded into messages or struck with the openings (step 2 in section 1 of `proofs/lower-bounds/reject-talk-steps.md`).

A block is a plain protocol in which each party's coins begin with its `M` pieces. The piece in the party's state is
never released, so it is one more coin. These limits of `LowerBounds.Reject.Talk` stay: the Gaussian model, honest play, all
but one party in the coalition, a statistical proof that reads no public key, hashes as ideal boxes, and a transcript
that holds no opening, in which neither a message nor the verdict reads another party's opening or the public key,
except through the challenges. All attempts have one set of widths and one split of the variance, and a block releases
one signature. The map `use` is fixed, and two attempts hold the same piece of a party or independent ones. So a map
that a public coin picks, and pieces that are public mixes or turns of a party's draws, are outside. -/
noncomputable section
namespace LowerBounds.Reject.Talk.Block
open MeasureTheory Real Function
open LowerBounds.Reject.Gauss (Vec State Weights level gain discount)
open scoped ENNReal

variable {T R n J M : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω]

/-- Exchange the piece in the state with piece `m`. -/
def swap (m : Fin M) (h : Hold R n ((Fin M → Vec R n) × Ω)) : Hold R n ((Fin M → Vec R n) × Ω) :=
  ((h.1.1, h.2.1 m), (update h.2.1 m h.1.2, h.2.2))

/-- Each party draws its `M` pieces independently, as it draws the piece of a single attempt, and then its other coins. -/
def Pieces (P : Plain T R n J D ((Fin M → Vec R n) × Ω) Msg) : Prop :=
  ∃ ν : Fin T → Measure Ω, ∀ j, IsProbabilityMeasure (ν j) ∧
    P.coins j = (Measure.pi fun _ => P.gauss.pieceDist j).prod (ν j)

/-- The chance of the passing transcript `tr`, which releases attempt `k`, when `j`'s key part is `s.1`, its piece in
attempt `k` is `s.2` and the others hold `x`. It is taken over `j`'s other pieces and coins. -/
def chance (use : Fin T → Fin J → Fin M) (P : Plain T R n J D ((Fin M → Vec R n) × Ω) Msg) (j : Fin T) (d : D)
    (x : Fin T → Hold R n ((Fin M → Vec R n) × Ω)) (tr : List Msg) (k : Fin J) (s : State R n) : ℝ≥0∞ :=
  P.coins j {c | P.Passes d (update x j (swap (use j k) (s, c))) tr k}

/-- For each party in turn, the proof simulates the passing transcript and that party's released response, against all
the others. -/
def KeyFree (use : Fin T → Fin J → Fin M) (P : Plain T R n J D ((Fin M → Vec R n) × Ω) Msg) (ε : ℝ) : Prop :=
  P.toSetting.KeyFree (chance use P) P.pass ε

/-- **Blocks of attempts.** The block passes with chance at most `J` times the bound for one attempt. -/
def LowerBound : Prop :=
  ∀ (T R n J M : ℕ) (D Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace Ω] [Countable Msg]
    (P : Plain T R n J D ((Fin M → Vec R n) × Ω) Msg) (use : Fin T → Fin J → Fin M) (τ ε b₀ K κ : ℝ) (w : Fin R → ℝ),
    P.Ok → Pieces P → P.gauss.PiecesOk → 0 < τ → P.ChallengesOk τ → Weights n τ w → P.gauss.Wide τ w b₀ → 0 < ε →
    KeyFree use P ε → 0 < K → T * gain ε K < 1 → 0 ≤ κ → κ ≤ 2 → κ ≤ level K * √(discount n τ w * T) * b₀ →
    P.pass ≤ ENNReal.ofReal (J * ((exp (-κ) / (1 - gain ε K)) ^ T / (1 - T * gain ε K)))

/-- A block of `T` parties in ML-DSA-65's setting, with an error of `2^-64`, passes with chance at most `J / N`. -/
def Needs (T N : ℕ) : Prop :=
  ∀ (J M : ℕ) (D Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace Ω] [Countable Msg]
    (P : Plain T 11 256 J D ((Fin M → Vec 11 256) × Ω) Msg) (use : Fin T → Fin J → Fin M),
    P.Ok → Pieces P → Mldsa65 P.toSetting → KeyFree use P (1 / 2 ^ 64) → P.pass ≤ J / N

/-- **ML-DSA-65's numbers**, with an opened commitment and the reference widths. -/
def AttemptsMldsa65 : Prop := Needs 9 66 ∧ Needs 13 1500 ∧ Needs 17 60000

end LowerBounds.Reject.Talk.Block
