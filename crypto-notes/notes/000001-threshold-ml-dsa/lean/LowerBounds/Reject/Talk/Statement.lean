import LowerBounds.Reject.Gauss.Statement
/-! # Talk does not lower the price of local tests

The parties, their key parts, their nonce pieces and the challenge are those of `LowerBounds.Reject.Gauss`. There the test
is any function of the parties' states. Here it is a *plain protocol*: the parties only send messages, from a countable
set, in any number of rounds. Each message is a function of the public data, the earlier messages, and the state and
private coins of its sender. All parties follow the protocol. The security proof is key-free and statistical: for each
party `j` in turn, against all the others, it produces the passing transcript and `j`'s response from the data and from
the other parties' states and coins.

* `LowerBound`: such a protocol obeys the bound for local tests, `Gauss.LocalTests`.
* `AttemptsMldsa65`: so with an opened commitment, at the reference widths, for hard key parts and an error of `2^-64`
  for each accepted response, one attempt on fresh states passes with chance at most 1/66, 1/1,500 and 1/60,000 at 9,
  13 and 17 parties. These counts hold at these widths or narrower. Wider nonces lower them (at 17 parties to 10,000
  at the best first width and 4,900 with both widths free, no steering and a premise on the hints, counting the verifier's
  refusals, outside Lean), and so does a hidden commitment.
* `ManyChallenges`: if one nonce meets `J` challenges and a passing transcript names one, the bound grows by a factor
  `J` at most, at the same error. It says nothing once `J` passes the count, and `LowerBound` is the case `J = 1`.
* `Rectangles`: the reason, as a fact about sets. If two tuples of states and coins give one transcript, so does each
  mixture of them. The proof draws from it that the chance of a transcript is a product over the parties.

The data may have any distribution, countable or not, and are independent of the parties' states and coins. They hold
all public coins, the coordinator's coins and every such string that two or more parties share. A shared piece or key
part in a response only translates it, which is step 1 in section 1 of `proofs/lower-bounds/reject-talk-steps.md`. The coordinator's messages are functions of
the data and the earlier messages,
so they need no place in the transcript.

**How a real protocol enters.** The transcript leaves out the commitments and the messages that open them. Neither a
message nor the verdict reads another party's opening or the public key, except through the challenge. Hashes, commitments and proofs
enter as ideal boxes, and the random oracle is covered in `proofs/lower-bounds/reject-oracle.md` and not in Lean. The other steps are in the model of
`proofs/lower-bounds/reject-talk.md`. A message that shows a party's
own part of the commitment or of the public key, an unsalted hash of it or a ciphertext that fixes it is plain. A
transcript that holds it has no key-free statistical simulation (step 6 in section 1 of `proofs/lower-bounds/reject-talk-steps.md`), so the claims say nothing
of it. A real number is no message, and only its
roundings are.

**What lies outside.** The limits of `LowerBounds.Reject.Gauss` hold here too: values are real and Gaussian, key parts are
independent, exactly `T` parties sign and all but one are in the coalition, the simulation does not read the public
key, and the model has no verifier, so the widths and the hardness of key parts are premises. Talk acts only on the
decision to pass and, for `J > 1`, on the choice of the challenge. The pieces are drawn once, and the split of the
nonce's variance reads neither data nor messages.
Computational proofs, dealt secrets and helpers that no coalition holds are outside. The claims bound one attempt on
fresh states, with no talk across attempts. The folders below treat calls to ideal functionalities (`Calls`), talk
across attempts (`Block`), a split that a public coin picks (`Split`) and a last check on the responses (`Check`). -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory Real Function Common
open LowerBounds.Reject.Gauss (Vec State hell Weights level gain discount negacyclic width65 HardKeys)
open scoped ENNReal

/-- What a party holds: its state and its private coins. -/
abbrev Hold (R n : ℕ) (Ω : Type) := State R n × Ω

/-- The parties and the public data. One nonce meets `J` challenges, and `J = 1` is the usual case. -/
structure Setting (T R n J : ℕ) (D Ω : Type) [MeasurableSpace D] [MeasurableSpace Ω] where
  /-- The distribution of the public data. -/
  data : Measure D
  /-- Challenge `k` under the data `d`, as a matrix that acts on each polynomial. -/
  chal : D → Fin J → Matrix (Fin n) (Fin n) ℝ
  /-- The nonce's width (standard deviation) on polynomial `r`. -/
  width : Fin R → ℝ
  /-- Party `j`'s share of the nonce's variance on polynomial `r`. -/
  share : Fin T → Fin R → ℝ
  /-- The deviation of party `j`'s key part on polynomial `r`. -/
  spread : Fin T → Fin R → ℝ
  /-- The distribution of party `j`'s private coins. -/
  coins : Fin T → Measure Ω

variable {T R n J : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω]

namespace Setting
variable (S : Setting T R n J D Ω)

/-- The same parties as a Gaussian model, which gives the distributions of key parts and pieces and the conditions on
them. Its index is the challenge matrix, so `S.gauss.mul c u` is `c u`. Its own data and test are not read. -/
def gauss : Gauss.Model T R n (Matrix (Fin n) (Fin n) ℝ) where
  data := PMF.pure 0
  chal := id
  width := S.width
  share := S.share
  spread := S.spread
  acc _ _ := 0

/-- Data and coins have probability distributions, and the challenges are measurable in the data. -/
def Ok : Prop :=
  IsProbabilityMeasure S.data ∧ (∀ j, IsProbabilityMeasure (S.coins j)) ∧ ∀ k a b, Measurable fun d => S.chal d k a b

/-- Each challenge has squared entries that sum to at least `n τ`, and stretches no vector by more than `τ`. -/
def ChallengesOk (τ : ℝ) : Prop :=
  ∀ d k, n * τ ≤ ∑ a, ∑ b, S.chal d k a b ^ 2 ∧
    ∀ v : Fin n → ℝ, ∑ b, (∑ a, S.chal d k a b * v a) ^ 2 ≤ τ ^ 2 * ∑ a, v a ^ 2

/-- *Honest play*: each party draws its state and its coins, independently of each other, of the other parties and of
the data. -/
def play : Measure (Fin T → Hold R n Ω) := Measure.pi fun j => (S.gauss.stateDist j).prod (S.coins j)

/-- The density of an event and of party `j`'s response `z` to the challenge `c`, given its key part `u`: the density of
its piece `y = z - c u` times the chance `q` of the event when `j` holds `(u, y)`. -/
def density (j : Fin T) (c : Matrix (Fin n) (Fin n) ℝ) (q : State R n → ℝ≥0∞) (u z : Vec R n) : ℝ :=
  S.gauss.pieceDensity j (z - S.gauss.mul c u) * (q (u, z - S.gauss.mul c u)).toReal

/-- The error of a simulation `G` against the coalition of all parties but `j`. Here `chance d x v k s` is the chance
that the attempt passes with challenge `k` and shows the coalition the view `v`, given the data `d`, what the others hold
in `x` and the state `s` of `j`. The error is the mean, over `d`, `x` and `j`'s key part `u`, of the squared Hellinger
distance between the true density of `(v, k, z)` and the simulation's. The simulation reads `d` and `x`, and not `u`.
The entry `x j` is a separate draw, so it gives the simulation coins and nothing more. -/
def simError {V : Type} (j : Fin T) (chance : D → (Fin T → Hold R n Ω) → V → Fin J → State R n → ℝ≥0∞)
    (G : V → Fin J → D × (Fin T → Hold R n Ω) × Vec R n → ℝ) : ℝ≥0∞ :=
  ∫⁻ d, ∫⁻ x, ∫⁻ u, ∑' v, ∑ k, ∫⁻ z,
    ENNReal.ofReal (hell (S.density j (S.chal d k) (chance d x v k) u z) (G v k (d, x, z)))
      ∂volume ∂S.gauss.keyDist j ∂S.play ∂S.data

/-- A *key-free* proof with error `ε` for each accepted response, in honest play: for each party some simulation errs by
at most `ε` times the chance `p` of a pass. -/
def KeyFree {V : Type} (chance : Fin T → D → (Fin T → Hold R n Ω) → V → Fin J → State R n → ℝ≥0∞) (p : ℝ≥0∞)
    (ε : ℝ) : Prop :=
  ∀ j, ∃ G, (∀ v k, Measurable (G v k)) ∧ S.simError j (chance j) G ≤ ENNReal.ofReal ε * p

end Setting

/-- A *plain protocol*. A transcript is a list of messages, the newest first. The claims take the messages from a
countable set. -/
structure Plain (T R n J : ℕ) (D Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace Ω]
    extends Setting T R n J D Ω where
  /-- Who speaks next, given the data and the messages so far. The value `none` ends the protocol. -/
  next : D → List Msg → Option (Fin T)
  /-- The message that party `j` sends, given the data, the messages so far and what `j` holds. -/
  send : Fin T → D → List Msg → Hold R n Ω → Msg
  /-- The outcome that a finished transcript states: `some k` is a pass with challenge `k`, and `none` a rejection. -/
  verdict : D → List Msg → Option (Fin J)

namespace Plain
variable (P : Plain T R n J D Ω Msg)

/-- The setting is sound, and the protocol's three functions are measurable. -/
def Ok : Prop :=
  P.toSetting.Ok ∧ (∀ tr a, MeasurableSet {d | P.next d tr = a}) ∧ (∀ tr a, MeasurableSet {d | P.verdict d tr = a}) ∧
    ∀ j tr m, MeasurableSet {p : D × Hold R n Ω | P.send j p.1 tr p.2 = m}

/-- The messages after `t` turns, when party `i` holds `x i`. -/
def run (d : D) (x : Fin T → Hold R n Ω) : ℕ → List Msg
  | 0 => []
  | t + 1 => match P.next d (run d x t) with
    | none => run d x t
    | some j => P.send j d (run d x t) (x j) :: run d x t

/-- The protocol ends with the transcript `tr`, which passes with challenge `k`. No bound is set on the number of
turns, and a run that never ends does not pass. -/
def Passes (d : D) (x : Fin T → Hold R n Ω) (tr : List Msg) (k : Fin J) : Prop :=
  (∃ t, P.run d x t = tr) ∧ P.next d tr = none ∧ P.verdict d tr = some k

/-- The chance that an attempt passes. -/
def pass : ℝ≥0∞ := ∫⁻ d, P.play {x | ∃ tr k, P.Passes d x tr k} ∂P.data

/-- The chance, over `j`'s coins, of the passing transcript `tr`, when `j`'s state is `s` and the others hold `x`. -/
def chance (j : Fin T) (d : D) (x : Fin T → Hold R n Ω) (tr : List Msg) (k : Fin J) (s : State R n) : ℝ≥0∞ :=
  P.coins j {ω | P.Passes d (update x j (s, ω)) tr k}

/-- For each party in turn, the proof simulates the passing transcript, which holds no opening of the commitment, and
that party's response, against all the others. -/
def KeyFree (ε : ℝ) : Prop := P.toSetting.KeyFree P.chance P.pass ε

end Plain

/-- **Rectangles.** If two tuples give one transcript, so does the first with one party's entry taken from the second. -/
def Rectangles : Prop :=
  ∀ (T R n J : ℕ) (D Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace Ω] (P : Plain T R n J D Ω Msg) d x x' tr k j,
    P.Passes d x tr k → P.Passes d x' tr k → P.Passes d (update x j (x' j)) tr k

/-- **Talk does not lower the bound for local tests.** Take any cut `K > 0` with `T x < 1` for `x = gain ε K`, and any
`κ ≤ 2` up to `level K · √(discount · T) · b₀`. A plain protocol with a key-free proof of error `ε` passes with chance
at most `(e^(-κ) / (1 - x))^T / (1 - T x)`. -/
def LowerBound : Prop :=
  ∀ (T R n : ℕ) (D Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace Ω] [Countable Msg]
    (P : Plain T R n 1 D Ω Msg) (τ ε b₀ K κ : ℝ) (w : Fin R → ℝ),
    P.Ok → P.gauss.PiecesOk → 0 < τ → P.ChallengesOk τ → Weights n τ w → P.gauss.Wide τ w b₀ → 0 < ε → P.KeyFree ε →
    0 < K → T * gain ε K < 1 → 0 ≤ κ → κ ≤ 2 → κ ≤ level K * √(discount n τ w * T) * b₀ →
    P.pass ≤ ENNReal.ofReal ((exp (-κ) / (1 - gain ε K)) ^ T / (1 - T * gain ε K))

/-- **Many challenges.** If one nonce meets `J` challenges and each passing transcript names one, the chance of a pass
is at most `J` times the bound, at the same error. -/
def ManyChallenges : Prop :=
  ∀ (T R n J : ℕ) (D Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace Ω] [Countable Msg]
    (P : Plain T R n J D Ω Msg) (τ ε b₀ K κ : ℝ) (w : Fin R → ℝ),
    P.Ok → P.gauss.PiecesOk → 0 < τ → P.ChallengesOk τ → Weights n τ w → P.gauss.Wide τ w b₀ → 0 < ε → P.KeyFree ε →
    0 < K → T * gain ε K < 1 → 0 ≤ κ → κ ≤ 2 → κ ≤ level K * √(discount n τ w * T) * b₀ →
    P.pass ≤ ENNReal.ofReal (J * ((exp (-κ) / (1 - gain ε K)) ^ T / (1 - T * gain ε K)))

/-- ML-DSA-65's setting with an opened commitment, as in `Gauss.Mldsa65`: eleven polynomials of 256 coefficients, the
reference widths, challenges with 49 coefficients `±1` and hard key parts. -/
def Mldsa65 (S : Setting T 11 256 J D Ω) : Prop :=
  S.gauss.PiecesOk ∧ S.width = width65 ∧ (∀ d k, ∃ c, IsChallenge c ∧ S.chal d k = negacyclic c) ∧ HardKeys S.gauss

/-- **ML-DSA-65's numbers**, with an opened commitment and the reference widths. A plain protocol with a key-free proof
of error `2^-64` passes with chance at most 1/66 at 9 parties, 1/1,500 at 13 and 1/60,000 at 17. -/
def AttemptsMldsa65 : Prop :=
  ∀ (D Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace Ω] [Countable Msg],
    (∀ P : Plain 9 11 256 1 D Ω Msg, P.Ok → Mldsa65 P.toSetting → P.KeyFree (1 / 2 ^ 64) → P.pass ≤ 1 / 66) ∧
    (∀ P : Plain 13 11 256 1 D Ω Msg, P.Ok → Mldsa65 P.toSetting → P.KeyFree (1 / 2 ^ 64) → P.pass ≤ 1 / 1500) ∧
    (∀ P : Plain 17 11 256 1 D Ω Msg, P.Ok → Mldsa65 P.toSetting → P.KeyFree (1 / 2 ^ 64) → P.pass ≤ 1 / 60000)

end LowerBounds.Reject.Talk
