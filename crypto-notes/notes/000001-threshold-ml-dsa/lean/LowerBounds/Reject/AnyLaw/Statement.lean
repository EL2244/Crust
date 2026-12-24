import LowerBounds.Reject.Gauss.Statement
/-! # Local nonces of any density: the envelope with an error

`T` parties sign. Party `j` holds a key part `u` and a nonce piece `y`, and offers the response `z = y + v`, where the
shift `v` is the challenge times `u`. Here key parts have any distribution, and pieces have any density on a commutative
group with an invariant measure: Lebesgue measure on real vectors, or counting measure on integer vectors or residues,
where every distribution has a density. A test passes or rejects the attempt, and a last check on the responses may still
refuse it. The proof is key-free and statistical: for each party in turn, against all the others, it produces that
party's response on the attempts that pass both, without its key part. Its error `ε` is a squared Hellinger distance with
no factor 1/2, counted for each attempt that passes test and check.

The bounds read a piece only through its *envelope*: at each response `z`, the mean of the shifted density
`f (z - v)` over the fraction `δ` of key parts that make it least. An error `ε` far below `δ` cannot ignore these key parts.

* `WeightedMean`: numbers that lie near one number in Hellinger distance have a mean near their weighted mean. The
  bound is linear in the numbers, which a sum over transcripts needs.
* `Reached` and `Coins`: the lowest values reach the envelope, measurably in the response, and coins do not lower it.
* `PlainTests`: if the parties only send messages from a countable set, the chance of a pass is at most about the
  integral of the product of the parties' envelopes against the check.
* `CheckedInputs` and `Products`: for any test in honest play the envelope is taken over all key parts together. It
  lies under a product of envelopes whose fractions multiply to `δ` or more.
* `FreeInputs`: for any test, if corrupt parties choose what they feed it, the masses of the envelopes multiply. This
  bound gains nothing from the check, and it reads each mass at its largest over the data. A proof that covers only a
  bounded number of redraws, or states that are fixed before the challenge, has `CheckedInputs` alone.

**The data** may have any distribution. A piece's density may read them, and key parts do not. Given the data, all key
parts, pieces and coins are independent. The data are meant to hold the challenge, public coins and messages that precede
the challenge, read no key part and open no share of the commitment. That such messages may move into the data is Lemma 8 (2) of
`proofs/lower-bounds/reject-counts.md`, for a countable transcript that the simulation covers and a challenge that is independent of states and coins given it
and the other data. The shift is any measurable function of the data and the key part, so the model is wider than this reading, and
at its edges the bounds are idle. If the data fix a piece, as an opened share of the commitment can, then no key-free
proof with a small error leaves a pass, unless one shift has nearly all the chance. If the data fix the shift, as a key string that they hold does, then the envelope
is the whole density and the bounds say nothing.

**The check** reads only the data and the responses. Of the checks in ML-DSA signing only the norm bound on the response
is of this kind. The bounds on the low bits and on `c t₀`, the count of hints and the verifier enter only through premise (V) of
`proofs/lower-bounds/any-law.md`, which bounds their chance by a function of the sum. The check does not read the transcript, as that of
`LowerBounds.Reject.Talk.Check` may.

**What lies outside.** The claims give no count: a count needs a bound on the envelope. They bound one attempt on fresh
states. Pieces that read the key part, real pieces with no density, key parts that depend on each other given the data,
fewer than `T - 1` corrupt parties, computational proofs, simulations that read the public key, many challenges for one
nonce, calls and talk across attempts are not covered. How a real protocol enters the model of messages is told in
`LowerBounds.Reject.Talk`, and in the model of `proofs/lower-bounds/reject-talk.md`, outside Lean. Coins that depend on a piece, the mean over dealt material and coins
that the coalition sees, and the singular part of a simulation are treated in Lemma 8 (3) and (4) of `proofs/lower-bounds/reject-counts.md`. The folders below
treat counts (`Covariance`), dependent
key shares (`Shares`) and many challenges (`Many`). -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw
open MeasureTheory ProbabilityTheory Real Function
open LowerBounds.Reject.Gauss (hell)
open scoped ENNReal NNReal

/-! ## The envelope -/

/-- A *weight* of height `1 / δ`: a function between 0 and `1 / δ` with mean 1. -/
def Weight {U : Type} [MeasurableSpace U] (μ : Measure U) (δ : ℝ) (w : U → ℝ≥0) : Prop :=
  Measurable w ∧ (∀ u, (w u : ℝ) ≤ 1 / δ) ∧ ∫⁻ u, w u ∂μ = 1

/-- The least weighted mean of `F` over all weights of height `1 / δ`. -/
def envelope {U : Type} [MeasurableSpace U] (μ : Measure U) (δ : ℝ) (F : U → ℝ≥0) : ℝ≥0∞ :=
  ⨅ (w : U → ℝ≥0) (_ : Weight μ δ w), ∫⁻ u, w u * F u ∂μ

/-- What an error `ε` gains from ignoring a fraction `δ` of the key parts. The error is a squared Hellinger distance with no
factor 1/2. -/
def gain (ε δ : ℝ) : ℝ := √ε * (1 + 1 / √δ)

/-- **A mean against a weighted mean.** For numbers `F u` and `G`, a weight `w` of height `1 / δ` and `0 < x < 1`,
`E F ≤ E[w F] / (1 - x) + (1 + δ^(-1/2))² E(√F - √G)² / x`. -/
def WeightedMean : Prop :=
  ∀ (U : Type) [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ] (F w : U → ℝ≥0) (G : ℝ≥0) (δ x : ℝ),
    Measurable F → 0 < δ → Weight μ δ w → 0 < x → x < 1 →
    ∫⁻ u, F u ∂μ ≤ ENNReal.ofReal (1 / (1 - x)) * ∫⁻ u, w u * F u ∂μ +
      ENNReal.ofReal ((1 + 1 / √δ) ^ 2 / x) * ∫⁻ u, ENNReal.ofReal (hell (F u) G) ∂μ

/-- **The lowest values reach the envelope.** For a family `F z`, some weight reaches it at each `z`: it is `1 / δ` below a
level `q z` and 0 above. The weight is measurable in `z` too, and so is the envelope. -/
def Reached : Prop :=
  ∀ (Z U : Type) [MeasurableSpace Z] [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ] (F : Z → U → ℝ≥0)
    (δ : ℝ), Measurable (uncurry F) → 0 < δ → δ ≤ 1 →
    (∃ (w : Z → U → ℝ≥0) (q : Z → ℝ≥0∞), Measurable (uncurry w) ∧ ∀ z, Weight μ δ (w z) ∧
      envelope μ δ (F z) = ∫⁻ u, w z u * F z u ∂μ ∧ ∀ u, (F z u < q z → (w z u : ℝ) = 1 / δ) ∧ (q z < F z u → w z u = 0)) ∧
    Measurable fun z => envelope μ δ (F z)

/-- **Coins do not lower the envelope.** Weights that also read independent coins give the same least mean. Outside
`0 < δ ≤ 1` no weight exists, and both sides are infinite. -/
def Coins : Prop :=
  ∀ (U Ω : Type) [MeasurableSpace U] [MeasurableSpace Ω] (μ : Measure U) [IsProbabilityMeasure μ] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (F : U → ℝ≥0) (δ : ℝ), Measurable F →
    envelope (μ.prod ν) δ (fun p => F p.1) = envelope μ δ F

/-- **A product of weights is a weight.** Over independent key parts, the envelope of a product lies under the product
of the envelopes, if their fractions multiply to `δ` or more. -/
def Products : Prop :=
  ∀ (T : ℕ) (U : Type) [MeasurableSpace U] (μ : Fin T → Measure U) [∀ j, IsProbabilityMeasure (μ j)]
    (F : Fin T → U → ℝ≥0) (δ : ℝ) (δ' : Fin T → ℝ), (∀ j, Measurable (F j)) → 0 < δ → (∀ j, 0 < δ' j ∧ δ' j ≤ 1) →
    δ ≤ ∏ j, δ' j → envelope (Measure.pi μ) δ (fun u => ∏ j, F j (u j)) ≤ ∏ j, envelope (μ j) (δ' j) (F j)

/-! ## The parties and the last check -/

/-- The parties, the public data and the last check. Key parts lie in `U`, and pieces and responses in the group `G`. -/
structure Parties (T : ℕ) (D U G : Type) [MeasurableSpace D] [MeasurableSpace U] [MeasurableSpace G] where
  /-- The measure to which densities on `G` refer. -/
  vol : Measure G
  /-- The distribution of the public data. -/
  data : Measure D
  /-- The distribution of party `j`'s key part. It does not read the data. -/
  key : Fin T → Measure U
  /-- The challenge under the data `d` times a key part. -/
  shift : D → U → G
  /-- The density of party `j`'s piece, given the data. -/
  piece : Fin T → D → G → ℝ≥0
  /-- The chance that the last check keeps a pass, given the data and the responses. -/
  keep : D → (Fin T → G) → ℝ≥0
  /-- A bound on that chance that reads only the sum of the responses. -/
  cap : D → G → ℝ≥0

variable {T : ℕ} {D U G Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace U] [MeasurableSpace G] [AddCommGroup G]
  [MeasurableSpace Ω]

namespace Parties
variable (P : Parties T D U G)

/-- The measure on `G` is σ-finite and invariant, data, key parts and pieces have probability distributions, all maps are
measurable, and the check keeps a pass with a chance of at most `cap d (∑ z) ≤ 1`. With `keep = cap = 1` there is no check. -/
def Ok : Prop :=
  (SigmaFinite P.vol ∧ P.vol.IsAddRightInvariant) ∧ IsProbabilityMeasure P.data ∧ (∀ j, IsProbabilityMeasure (P.key j)) ∧
    (∀ j, Measurable (uncurry (P.piece j)) ∧ ∀ d, ∫⁻ y, P.piece j d y ∂P.vol = 1) ∧ Measurable (uncurry P.shift) ∧
    Measurable (uncurry P.keep) ∧ Measurable (uncurry P.cap) ∧ (∀ d z, P.keep d z ≤ P.cap d (∑ j, z j)) ∧ ∀ d z, P.cap d z ≤ 1

/-- The distribution of party `j`'s piece, given the data. -/
def pieceDist (j : Fin T) (d : D) : Measure G := P.vol.withDensity fun y => P.piece j d y

/-- The honest distribution of party `j`'s state, its key part and its piece, which are independent given the data. -/
def stateDist (j : Fin T) (d : D) : Measure (U × G) := (P.key j).prod (P.pieceDist j d)

/-- The response `y + v` of a party with the state `(u, y)`. -/
def response (d : D) (s : U × G) : G := s.2 + P.shift d s.1

/-- The density of an event and of party `j`'s response `z`, given its key part `u`: the density of its piece `y = z - v`
times the chance `q` of the event when `j` holds `(u, y)`. -/
def density (j : Fin T) (d : D) (q : U × G → ℝ) (u : U) (z : G) : ℝ :=
  P.piece j d (z - P.shift d u) * q (u, z - P.shift d u)

/-- The envelope of party `j`'s piece at the response `z`. -/
def low (δ : ℝ) (j : Fin T) (d : D) (z : G) : ℝ≥0∞ := envelope (P.key j) δ fun u => P.piece j d (z - P.shift d u)

/-- The envelope of the joint density of all pieces, over all key parts together. -/
def lowJoint (δ : ℝ) (d : D) (z : Fin T → G) : ℝ≥0∞ :=
  envelope (Measure.pi P.key) δ fun u => ∏ j, P.piece j d (z j - P.shift d (u j))

/-- The mean over the data of the integral of `g` against the bound on the check, over all tuples of responses. -/
def kept (g : D → (Fin T → G) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ d, ∫⁻ z, g d z * P.cap d (∑ j, z j) ∂Measure.pi (fun _ => P.vol) ∂P.data

end Parties

/-! ## Any test -/

/-- A test of any kind. Coins that are independent of the states are averaged into its chance. -/
structure Test (T : ℕ) (D U G : Type) [MeasurableSpace D] [MeasurableSpace U] [MeasurableSpace G]
    extends Parties T D U G where
  /-- The chance that the test passes, given the data and the states that the parties feed it. -/
  acc : D → (Fin T → U × G) → ℝ≥0

namespace Test
variable (M : Test T D U G)

/-- The parties are sound, and the test is a measurable chance. -/
def Ok : Prop := M.toParties.Ok ∧ Measurable (uncurry M.acc) ∧ ∀ d x, M.acc d x ≤ 1

/-- The chance that test and check both pass. -/
def both (d : D) (x : Fin T → U × G) : ℝ≥0 := M.acc d x * M.keep d fun i => M.response d (x i)

/-- *Free inputs*: after seeing the data `d`, a corrupt party redraws honest states until one falls in `B d`. Any
measurable sets of positive chance are allowed. An honest party has `B d = univ`. -/
def Allowed (j : Fin T) (B : D → Set (U × G)) : Prop :=
  MeasurableSet {p : D × (U × G) | p.2 ∈ B p.1} ∧ ∀ d, M.stateDist j d (B d) ≠ 0

/-- The distribution of all states when party `i` plays `B i`. -/
def playDist (B : Fin T → D → Set (U × G)) (d : D) : Measure (Fin T → U × G) :=
  Measure.pi fun i => (M.stateDist i d)[|B i d]

/-- The chance of a pass when party `i` plays `B i`. -/
def pass (B : Fin T → D → Set (U × G)) : ℝ≥0∞ := ∫⁻ d, ∫⁻ x, M.both d x ∂M.playDist B d ∂M.data

/-- The chance of a pass when all parties are honest. -/
def passHonest : ℝ≥0∞ := M.pass fun _ _ => Set.univ

/-- The error of a simulation `S` of party `j`'s response on a pass, when party `i` plays `B i`: the mean, over the data,
the states `x` and `j`'s key part `u`, of the squared Hellinger distance between the true density and `S`. The simulation
reads the data and `x`, and not `u`. The entry `x j` is a separate draw, so it gives the simulation coins and nothing more. -/
def simError (j : Fin T) (B : Fin T → D → Set (U × G)) (S : D × (Fin T → U × G) × G → ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ d, ∫⁻ x, ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hell (M.density j d (fun s => M.both d (update x j s)) u z) (S (d, x, z)))
    ∂M.vol ∂M.key j ∂M.playDist B d ∂M.data

/-- A key-free proof under *checked inputs*: it covers honest play, with error `ε` for each pass. -/
def KeyFreeChecked (ε : ℝ) : Prop :=
  ∀ j, ∃ S, Measurable S ∧ M.simError j (fun _ _ => Set.univ) S ≤ ENNReal.ofReal ε * M.passHonest

/-- A key-free proof under *free inputs*: it covers each allowed play in which `j` is honest. The chance of a pass is
counted for honest play or for the play at hand, whichever is larger. -/
def KeyFree (ε : ℝ) : Prop :=
  ∀ (j : Fin T) (B : Fin T → D → Set (U × G)), (∀ i, M.Allowed i (B i)) → (B j = fun _ => Set.univ) →
    ∃ S, Measurable S ∧ M.simError j B S ≤ ENNReal.ofReal ε * max M.passHonest (M.pass B)

end Test

/-! ## Plain tests -/

/-- A *plain protocol*, as in `LowerBounds.Reject.Talk`: the parties only send messages. A transcript is a list of messages,
the newest first. A party holds its state and private coins in `Ω`. -/
structure Plain (T : ℕ) (D U G Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace U] [MeasurableSpace G]
    [MeasurableSpace Ω] extends Parties T D U G where
  /-- The distribution of party `j`'s private coins. -/
  coins : Fin T → Measure Ω
  /-- Who speaks next, given the data and the messages so far. The value `none` ends the protocol. -/
  next : D → List Msg → Option (Fin T)
  /-- The message that party `j` sends, given the data, the messages so far and what `j` holds. -/
  send : Fin T → D → List Msg → (U × G) × Ω → Msg
  /-- Whether a finished transcript passes. -/
  verdict : D → List Msg → Bool

namespace Plain
variable (P : Plain T D U G Ω Msg)

/-- The parties are sound, coins have probability distributions, and the protocol's three functions are measurable. -/
def Ok : Prop :=
  P.toParties.Ok ∧ (∀ j, IsProbabilityMeasure (P.coins j)) ∧ (∀ tr a, MeasurableSet {d | P.next d tr = a}) ∧
    (∀ tr, MeasurableSet {d | P.verdict d tr}) ∧ ∀ j tr m, MeasurableSet {p : D × (U × G) × Ω | P.send j p.1 tr p.2 = m}

/-- *Honest play*: given the data, each party draws its state and its coins independently. -/
def play (d : D) : Measure (Fin T → (U × G) × Ω) := Measure.pi fun j => (P.stateDist j d).prod (P.coins j)

/-- The messages after `t` turns, when party `i` holds `x i`. -/
def run (d : D) (x : Fin T → (U × G) × Ω) : ℕ → List Msg
  | 0 => []
  | t + 1 => match P.next d (run d x t) with
    | none => run d x t
    | some j => P.send j d (run d x t) (x j) :: run d x t

/-- The protocol ends with the passing transcript `tr`. A run that never ends does not pass. -/
def Passes (d : D) (x : Fin T → (U × G) × Ω) (tr : List Msg) : Prop :=
  (∃ t, P.run d x t = tr) ∧ P.next d tr = none ∧ P.verdict d tr

/-- The chance that protocol and check both pass. -/
def pass : ℝ≥0∞ :=
  ∫⁻ d, ∫⁻ x in {x | ∃ tr, P.Passes d x tr}, P.keep d (fun i => P.response d (x i).1) ∂P.play d ∂P.data

/-- The chance of the passing transcript `tr` and of a kept pass, over `j`'s coins, when `j`'s state is `s` and the others
hold `x`. -/
def chance (j : Fin T) (d : D) (x : Fin T → (U × G) × Ω) (tr : List Msg) (s : U × G) : ℝ :=
  (P.coins j).real {ω | P.Passes d (update x j (s, ω)) tr} *
    P.keep d (update (fun i => P.response d (x i).1) j (P.response d s))

/-- The error of a simulation `S` of the passing transcript and of `j`'s response. It reads the data and what the others
hold, and not `j`'s key part `u`. The entry `x j` is a separate draw. -/
def simError (j : Fin T) (S : List Msg → D × (Fin T → (U × G) × Ω) × G → ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ d, ∫⁻ x, ∫⁻ u, ∑' tr, ∫⁻ z, ENNReal.ofReal (hell (P.density j d (P.chance j d x tr) u z) (S tr (d, x, z)))
    ∂P.vol ∂P.key j ∂P.play d ∂P.data

/-- A key-free proof in honest play, with error `ε` for each pass. -/
def KeyFree (ε : ℝ) : Prop := ∀ j, ∃ S, (∀ tr, Measurable (S tr)) ∧ P.simError j S ≤ ENNReal.ofReal ε * P.pass

end Plain

/-! ## The three bounds -/

/-- **Plain tests.** With `x = gain ε δ` and `T x < 1`, the chance `p` of a pass has `(1 - T x) (1 - x)^T p` at most the
integral of the product of the envelopes against the bound on the check. -/
def PlainTests : Prop :=
  ∀ (T : ℕ) (D U G Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace U] [MeasurableSpace G] [AddCommGroup G]
    [MeasurableAdd₂ G] [MeasurableNeg G] [MeasurableSpace Ω] [Countable Msg] (P : Plain T D U G Ω Msg) (ε δ : ℝ),
    P.Ok → 0 < ε → P.KeyFree ε → 0 < δ → δ ≤ 1 → T * gain ε δ < 1 →
    ENNReal.ofReal ((1 - T * gain ε δ) * (1 - gain ε δ) ^ T) * P.pass ≤ P.kept fun d z => ∏ j, P.low δ j d (z j)

/-- **Checked inputs.** With `x = gain (T ε) δ < 1`, `(1 - x)² p` is at most the integral of the joint envelope against
the bound on the check. -/
def CheckedInputs : Prop :=
  ∀ (T : ℕ) (D U G : Type) [MeasurableSpace D] [MeasurableSpace U] [MeasurableSpace G] [AddCommGroup G]
    [MeasurableAdd₂ G] [MeasurableNeg G] (M : Test T D U G) (ε δ : ℝ),
    M.Ok → 0 < ε → M.KeyFreeChecked ε → 0 < δ → δ ≤ 1 → gain (T * ε) δ < 1 →
    ENNReal.ofReal ((1 - gain (T * ε) δ) ^ 2) * M.passHonest ≤ M.kept (M.lowJoint δ)

/-- **Free inputs.** With `x = gain ε δ < 1`, let party `j`'s envelope have mass at most `b j` under all data. Then
`(1 - x)^(2 T) p` is at most the product of the `b j`. -/
def FreeInputs : Prop :=
  ∀ (T : ℕ) (D U G : Type) [MeasurableSpace D] [MeasurableSpace U] [MeasurableSpace G] [AddCommGroup G]
    [MeasurableAdd₂ G] [MeasurableNeg G] (M : Test T D U G) (ε δ : ℝ) (b : Fin T → ℝ≥0∞),
    M.Ok → 0 < ε → M.KeyFree ε → 0 < δ → δ ≤ 1 → gain ε δ < 1 → (∀ j d, ∫⁻ z, M.low δ j d z ∂M.vol ≤ b j) →
    ENNReal.ofReal ((1 - gain ε δ) ^ (2 * T)) * M.passHonest ≤ ∏ j, b j

end LowerBounds.Reject.AnyLaw
