import LowerBounds.Reject.Talk.Statement
/-! # Messages may pick the split of the nonce

In `LowerBounds.Reject.Talk.Block` all attempts of a block have one set of widths and one split of the nonce's variance. Here
attempt `k` has widths `wd k` and a split `sh k` of its own. The parties draw ahead all that the attempts need, talk in a
plain protocol, and the passing transcript names the attempt whose responses are released. So the messages pick the
split among `J`, and they may read key parts, pieces and coins to do so. The pieces of a party may depend on each other:
fresh pieces, shared pieces, sums of one or two parts of one variance and scalings of one draw all fit (`Witness/Pieces.lean`).
That every joint distribution of pieces and coins fits is not shown. A protocol that picks first and draws afterwards
enters by drawing the pieces of all attempts ahead (step 3 in section 1 of `proofs/lower-bounds/reject-talk-steps.md`).

* `SumBound`: the block passes with chance at most the sum of the attempts' bounds, each as in `Talk.LowerBound` at one cut `K` for all.
* `LowerBound`: so it passes with chance at most `J` times the bound of the weakest attempt.
* `Menu`: in the other claims the widths and splits are fixed ahead. The same sum holds if a public coin, which may hold
  the challenges, picks the menu of `J` attempts. One exponent for each place serves all values of the coin, so the
  weakest value sets it.
* `AttemptsMldsa65`: with an opened commitment, at the reference widths or narrower, for hard key parts and an error of
  `2^-64`, it passes with chance at most `J / 66`, `J / 1,500` and `J / 60,000` at 9, 13 and 17 parties, for any splits. This
  says nothing once `J` passes the count, as when each party names one of two shares and `J = 2^T`.

`J` counts the triples of a challenge, a split and a choice of pieces that a passing transcript can name. As for blocks,
the claims bound neither pieces nor bytes nor the mean length of a run, a block releases one signature, and the error
is `ε` for each passing block and covers all its talk.

A party's coins hold all that it draws for the attempts. The piece in its state is never released, so it is one more
coin, and the protocol's own widths and shares govern this piece alone. The limits of `LowerBounds.Reject.Talk` stay, but for
those on talk and on the split: the Gaussian model with no verifier, so that widths and hardness are premises,
independent key parts, honest play, exactly `T` signers with all but one in the coalition, a statistical proof that reads
no public key, no calls, dealt secrets or helpers, hashes as ideal boxes, and a transcript that holds no opening, in
which neither a message nor the verdict reads another party's opening or the public key, except through the
challenges. All attempts share the key parts, and each party has a positive share in each, so messages that pick the
signers are outside. So is a share that a party picks in private and never names. -/
noncomputable section
namespace LowerBounds.Reject.Talk.Block.Choice
open MeasureTheory Real Function
open LowerBounds.Reject.Gauss (Vec State hell Weights level gain discount)
open scoped ENNReal

variable {T R n J : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω]

/-- What tells the attempts of a block apart. -/
structure Plan (T R n J : ℕ) (Ω : Type) where
  /-- The nonce's width on polynomial `r` in attempt `k`. -/
  wd : Fin J → Fin R → ℝ
  /-- Party `j`'s share of the nonce's variance on polynomial `r` in attempt `k`. -/
  sh : Fin J → Fin T → Fin R → ℝ
  /-- `fill j k (y, ω)` draws party `j`'s coins given that its piece in attempt `k` is `y`, from a fresh draw `ω`. -/
  fill : Fin T → Fin J → Vec R n × Ω → Ω

section
variable (A : Plan T R n J Ω) (P : Plain T R n J D Ω Msg)

/-- The setting of attempt `k`: that of the protocol, with the widths and the split of `k`. -/
def attempt (k : Fin J) : Setting T R n J D Ω := { P.toSetting with width := A.wd k, share := A.sh k }

/-- If `y` has the distribution that the widths and the split of `k` give a piece, then `fill j k (y, ω)` has the distribution
of `j`'s coins. So the pair of both is the joint distribution of the piece in attempt `k` and the coins. -/
def Pieces : Prop :=
  ∀ j k, MeasurePreserving (A.fill j k) (((attempt A P k).gauss.pieceDist j).prod (P.coins j)) (P.coins j)

/-- The chance of the passing transcript `tr`, which releases attempt `k`, when `j`'s key part is `s.1`, its piece in
attempt `k` is `s.2` and the others hold `x`. It is taken over the piece in `j`'s state and all else that `j` draws. -/
def chance (j : Fin T) (d : D) (x : Fin T → Hold R n Ω) (tr : List Msg) (k : Fin J) (s : State R n) : ℝ≥0∞ :=
  (P.gauss.pieceDist j).prod (P.coins j) {c | P.Passes d (update x j ((s.1, c.1), A.fill j k (s.2, c.2))) tr k}

/-- The error of a simulation `G`, as in `Setting.simError`, where the response has the density of the released attempt. -/
def simError (j : Fin T) (G : List Msg → Fin J → D × (Fin T → Hold R n Ω) × Vec R n → ℝ) : ℝ≥0∞ :=
  ∫⁻ d, ∫⁻ x, ∫⁻ u, ∑' tr, ∑ k, ∫⁻ z,
    ENNReal.ofReal (hell ((attempt A P k).density j (P.chal d k) (chance A P j d x tr k) u z) (G tr k (d, x, z)))
      ∂volume ∂P.gauss.keyDist j ∂P.play ∂P.data

/-- For each party in turn, the proof simulates the passing transcript and that party's released response, against all
the others, and errs by at most `ε` times the chance of a pass. -/
def KeyFree (ε : ℝ) : Prop :=
  ∀ j, ∃ G, (∀ tr k, Measurable (G tr k)) ∧ simError A P j G ≤ ENNReal.ofReal ε * P.pass

/-- The block is sound, and attempt `k` meets the conditions of `Talk.LowerBound` at the cut `K` and the exponent `κ k`, for
some weights and some `b₀` of its own. -/
def Meets (τ K : ℝ) (κ : Fin J → ℝ) : Prop :=
  P.Ok ∧ Pieces A P ∧ P.ChallengesOk τ ∧ ∀ k, (attempt A P k).gauss.PiecesOk ∧ 0 ≤ κ k ∧ κ k ≤ 2 ∧
    ∃ w b₀, Weights n τ w ∧ (attempt A P k).gauss.Wide τ w b₀ ∧ κ k ≤ level K * √(discount n τ w * T) * b₀

end

/-- **The bounds of the attempts add up.** -/
def SumBound : Prop :=
  ∀ (T R n J : ℕ) (D Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace Ω] [Countable Msg] (A : Plan T R n J Ω)
    (P : Plain T R n J D Ω Msg) (τ ε K : ℝ) (κ : Fin J → ℝ),
    0 < τ → 0 < ε → 0 < K → T * gain ε K < 1 → Meets A P τ K κ → KeyFree A P ε →
    P.pass ≤ ENNReal.ofReal (∑ k, (exp (-κ k) / (1 - gain ε K)) ^ T / (1 - T * gain ε K))

/-- **A split that messages pick among `J` gains at most a factor `J`** over the bound that all attempts meet. -/
def LowerBound : Prop :=
  ∀ (T R n J : ℕ) (D Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace Ω] [Countable Msg] (A : Plan T R n J Ω)
    (P : Plain T R n J D Ω Msg) (τ ε K κ : ℝ),
    0 < τ → 0 < ε → 0 < K → T * gain ε K < 1 → Meets A P τ K (fun _ => κ) → KeyFree A P ε →
    P.pass ≤ ENNReal.ofReal (J * ((exp (-κ) / (1 - gain ε K)) ^ T / (1 - T * gain ε K)))

/-- **A public coin may pick the menu.** The coin `a` is drawn before the states and picks the plan and the protocol. As in
`Talk.Split`, the error is measurable in the coin and is counted in the mean over it, and the chance of a pass is a
lower integral if it is not measurable in the coin. -/
def Menu : Prop :=
  ∀ (T R n J : ℕ) (C D Ω Msg : Type) [MeasurableSpace C] [MeasurableSpace D] [MeasurableSpace Ω] [Countable Msg]
    (μ : Measure C) [IsProbabilityMeasure μ] (A : C → Plan T R n J Ω) (P : C → Plain T R n J D Ω Msg) (τ ε K : ℝ)
    (κ : Fin J → ℝ), 0 < τ → 0 < ε → 0 < K → T * gain ε K < 1 → (∀ a, Meets (A a) (P a) τ K κ) →
    (∀ j, ∃ G : C → List Msg → Fin J → D × (Fin T → Hold R n Ω) × Vec R n → ℝ, (∀ a tr k, Measurable (G a tr k)) ∧
      Measurable (fun a => simError (A a) (P a) j (G a)) ∧
      ∫⁻ a, simError (A a) (P a) j (G a) ∂μ ≤ ENNReal.ofReal ε * ∫⁻ a, (P a).pass ∂μ) →
    ∫⁻ a, (P a).pass ∂μ ≤ ENNReal.ofReal (∑ k, (exp (-κ k) / (1 - gain ε K)) ^ T / (1 - T * gain ε K))

/-- A block of `T` parties whose attempts all lie in ML-DSA-65's setting, with an error of `2^-64`, passes with chance at
most `J / N`. -/
def Needs (T N : ℕ) : Prop :=
  ∀ (J : ℕ) (D Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace Ω] [Countable Msg] (A : Plan T 11 256 J Ω)
    (P : Plain T 11 256 J D Ω Msg),
    P.Ok → Pieces A P → (∀ k, Mldsa65 (attempt A P k)) → KeyFree A P (1 / 2 ^ 64) → P.pass ≤ J / N

/-- **ML-DSA-65's numbers**, with an opened commitment and the reference widths. -/
def AttemptsMldsa65 : Prop := Needs 9 66 ∧ Needs 13 1500 ∧ Needs 17 60000

end LowerBounds.Reject.Talk.Block.Choice
