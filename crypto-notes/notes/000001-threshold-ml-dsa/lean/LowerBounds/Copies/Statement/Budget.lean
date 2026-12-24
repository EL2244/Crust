import LowerBounds.Copies.Statement.Net
import LowerBounds.Leak.Statement
/-! # Honest processes that never meet share one budget

A key that signs with no rejection test leaks in each response, and some number `Q` of responses, the ceiling, gives it
away. `LowerBounds.Leak` proves one ceiling. Such a key must stop before `Q`. Here the attacker holds `T - 1` parties and signs with
each honest process in a world of its own. All responses leak on one key, so whatever the lone processes would each
give, the attacker gets in sum.

The processes `ι` are the honest ones. For a key that serves any `T` of `N` parties there are `N - T + 1` of them when the
key is made. Copies started from one stored record are processes with equal first states. Worlds may split at any
time, so the bounds also hold after an earlier history, and for a process that is cut off and replaced.

The model is one step removed from a protocol, and the recoding is in section 2 of proofs/lower-bounds/copies.md. A session is one step of one process, which
draws the hidden part of the nonce in that step. A protocol that commits first fits if no decision reads the nonce before
the challenge. A nonce that is held in the state, or expanded from a stored seed, fits only with `v = B²`. Each attempt is
answered, so a process that refuses on a public test of the challenge must be recoded: it draws the refusal first, and
`chal` is the distribution of accepted challenges. `Filtered` proves this step and a ceiling for it. The estimate reads only the responses,
so `Q` is the point of total break, far above the caps that designs take from a lattice estimate. -/
noncomputable section
namespace LowerBounds.Copies
open Classical Finset Common LowerBounds.Leak
open scoped ENNReal NNReal

/-- An honest process that signs with no rejection test, with one step for each session. On an input it gives a next state and an output,
and it may make an attempt, which fixes the part `y` of the nonce that the attacker does not know. It may decide from
all that it has seen, its own nonces and earlier challenges included. Then it learns the challenge and responds. -/
structure Signing (St In Out : Type) (ℓ : ℕ) where
  act : ℕ → St → In → PMF (St × Out × Option (Vec ℓ ℤ))
  learn : St → Poly → St

/-- What the attacker sees in one step: the output and, in an attempt, `c` with `y + c s`. It gets this value from the
honest response by adding its own parties' key parts and removing their nonce pieces. -/
abbrev Seen (Out : Type) (ℓ : ℕ) := Out × Option (Poly × Vec ℓ ℤ)

/-- A key with its honest processes. The point `ω` fixes all that is drawn first: the key, the first states, the random
oracles, and the record `K` of the corrupt parties with the attacker's coins. -/
structure Capped (Ω K ι St In Out : Type) (ℓ : ℕ) where
  start : PMF Ω
  key : Ω → Vec ℓ ℤ
  first : Ω → ι → St
  record : Ω → K
  who : ℕ → ι
  code : Signing St In Out ℓ
  chal : PMF Poly

variable {Ω K ι W St In Out : Type} {ℓ : ℕ}

/-- The responses that the attacker has seen, in order. -/
def samples (h : List (Seen Out ℓ)) : List (Poly × Vec ℓ ℤ) := h.filterMap Prod.snd

/-- An estimate of the key from challenges and responses. -/
abbrev Estimate (ℓ : ℕ) := List (Poly × Vec ℓ ℤ) → Vec ℓ ℤ

/-- A ceiling: from `Q` responses the estimate returns the key but for the chance `ε`. It must do so against each signer of
`LowerBounds.Leak` with challenges from `ν`, a key of size at most `η`, and nonces of mean square `v` and size `B` at most. -/
def Ceiling (ν : PMF Poly) (v : ℝ≥0) (η B : ℕ) (est : Estimate ℓ) (Q : ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ (St α : Type) (P : Signer St α Poly) (st : St) (y : α → Vec ℓ ℤ) (s : Vec ℓ ℤ), size s ≤ η → P.MeanSq y v →
    (P.run ν Q st).toOuterMeasure {L | est (Leak.shown y s L) ≠ s ∧ ∀ p ∈ L, size (y p.1) ≤ B} ≤ ε

namespace Capped
variable (S : Capped Ω K ι St In Out ℓ)

/-- The network under the key `s`. Each attempt meets a fresh challenge `c` and shows `y + c s`. -/
def net (s : Vec ℓ ℤ) : Net ι St In (Seen Out ℓ) where
  who := S.who
  step t st m := (S.code.act t st m).bind fun r => match r.2.2 with
    | none => PMF.pure (r.1, r.2.1, none)
    | some y => S.chal.map fun c => (S.code.learn r.1 c, r.2.1, some (c, y + scale c s))

/-- The key and all that the attacker `A` sees in `n` steps. It starts from the corrupt parties' record alone. -/
def play (A : K → List (Seen Out ℓ) → In) (n : ℕ) : PMF (Vec ℓ ℤ × List (Seen Out ℓ)) :=
  S.start.bind fun ω => ((S.net (S.key ω)).run (A (S.record ω)) n (S.first ω, [])).map fun x => (S.key ω, x.2)

/-- The number of responses that process `i` has given. -/
def answers (i : ι) (h : List (Seen Out ℓ)) : ℕ :=
  (h.mapIdx fun t o => if S.who t = i ∧ o.2.isSome then 1 else 0).sum

/-- The class: a key of size at most `η`, and hidden nonce parts of size at most `B` whose coefficients have mean square at
most `v`, given the whole state of the process and that an attempt is made. The choice `v = B²` always serves. -/
structure Short (v : ℝ≥0) (η B : ℕ) : Prop where
  key : ∀ ω, size (S.key ω) ≤ η
  nonce : ∀ t st m, ∀ r ∈ (S.code.act t st m).support, ∀ y ∈ r.2.2, size y ≤ B
  square : ∀ t st m k, mean (S.code.act t st m) (fun r => r.2.2.elim 0 fun y => .ofReal ((y k : ℝ) ^ 2)) ≤
    v * (S.code.act t st m).toOuterMeasure {r | r.2.2.isSome}

variable (π : Worlds ι W) (A : K → W → List (Option (Seen Out ℓ)) → In) (quiet : In) (n : ℕ)

/-- The run in which all worlds are played at once. -/
def together : PMF (Vec ℓ ℤ × List (Seen Out ℓ)) := S.play (fun k => π.merged S.who (A k)) n

/-- The number of responses that process `i` gives when its world is played alone. -/
def lone (i : ι) : PMF ℕ := (S.play (fun k => π.alone S.who (A k) quiet i) n).map fun z => S.answers i z.2

/-- The chance that the estimate from the first `Q` responses in the run of all worlds is the key. -/
def win (est : Estimate ℓ) (Q : ℕ) : ℝ≥0∞ :=
  (S.together π A n).toOuterMeasure {z | est ((samples z.2).take Q) = z.1}
end Capped

/-- **The rounded mean is a ceiling**, for fair challenges of weight `τ`, with no heuristic. -/
def MeanIsCeiling : Prop :=
  ∀ (ℓ τ Q η B : ℕ) (v : ℝ≥0) (ν : PMF Poly), 0 < τ → 0 < Q → 0 < v → Fair ν → (∀ c ∈ ν.support, c ∈ Ball τ) →
    Ceiling ν v η B (average (ℓ := ℓ) τ) Q (.ofReal (bound ℓ τ Q v η B))

/-- **`Q` responses give the key, wherever they come from.** Under any attacker, the chance that `Q` responses are seen
and the estimate is wrong is at most `ε`. -/
def Recovery : Prop :=
  ∀ (Ω K ι St In Out : Type) (ℓ Q n η B : ℕ) (v : ℝ≥0) (ε : ℝ≥0∞) (est : Estimate ℓ) (S : Capped Ω K ι St In Out ℓ)
    (A : K → List (Seen Out ℓ) → In), S.Short v η B → Ceiling S.chal v η B est Q ε →
    (S.play A n).toOuterMeasure {z | Q ≤ (samples z.2).length ∧ est ((samples z.2).take Q) ≠ z.1} ≤ ε

/-- **The shared budget, for sure counts.** Let the numbers `X i` sum to `Q` or more. The attack fails only if some
process gives fewer than `X i` responses, which is as likely as in its lone run, or if the estimate fails. -/
def SureBudget : Prop :=
  ∀ (Ω K ι W St In Out : Type) [Fintype ι] (ℓ Q n η B : ℕ) (v : ℝ≥0) (ε : ℝ≥0∞) (est : Estimate ℓ)
    (S : Capped Ω K ι St In Out ℓ) (π : Worlds ι W) (A : K → W → List (Option (Seen Out ℓ)) → In) (quiet : In)
    (X : ι → ℕ), S.Short v η B → Ceiling S.chal v η B est Q ε → Q ≤ ∑ i, X i →
    1 ≤ S.win π A n est Q + ∑ i, (S.lone π A quiet n i).toOuterMeasure {x | x < X i} + ε

/-- **The shared budget, for mean counts.** For any cut-off `c`, the mean lone counts, each cut at `c`, sum to at most `Q`
and a term that is small when the attack seldom wins. -/
def MeanBudget : Prop :=
  ∀ (Ω K ι W St In Out : Type) [Fintype ι] (ℓ Q n η B c : ℕ) (v : ℝ≥0) (ε : ℝ≥0∞) (est : Estimate ℓ)
    (S : Capped Ω K ι St In Out ℓ) (π : Worlds ι W) (A : K → W → List (Option (Seen Out ℓ)) → In) (quiet : In),
    S.Short v η B → Ceiling S.chal v η B est Q ε →
    ∑ i, mean (S.lone π A quiet n i) (fun x => (min x c : ℕ)) ≤ Q + Fintype.card ι * c * (S.win π A n est Q + ε)

/-- **Copies pool their leakage.** Let each of `M` processes respond at least once with chance `p` in its lone run, as
copies of one stored record do when a process started from that record serves at all. If `M p ≥ 2 Q`, the attack wins
with chance at least `p / 2 - ε`. -/
def CopiesPool : Prop :=
  ∀ (Ω K W St In Out : Type) (M ℓ Q n η B : ℕ) (v : ℝ≥0) (ε p : ℝ≥0∞) (est : Estimate ℓ)
    (S : Capped Ω K (Fin M) St In Out ℓ) (π : Worlds (Fin M) W) (A : K → W → List (Option (Seen Out ℓ)) → In)
    (quiet : In), S.Short v η B → Ceiling S.chal v η B est Q ε → 0 < M →
    (∀ i, p ≤ (S.lone π A quiet n i).toOuterMeasure {x | 1 ≤ x}) → 2 * Q ≤ M * p → p / 2 ≤ S.win π A n est Q + ε

/-- **At 17 of 25.** Nine parties are honest. Take the block `s₂` of a key of size at most 68, and honest nonce pieces of
root mean square at most 6,000 and size at most 48,000. If each honest party, alone with the 16 corrupt ones, gives a
ninth of `2^26` responses but for a chance `δ`, the rounded mean is `s₂` with chance at least `15/16 - 9 δ`. This block is
seen if the commitment is opened whole and `t₀` is public, and then it gives the key (`LowerBounds.Leak`). -/
def ShareAt17Of25 : Prop :=
  ∀ (Ω K W St In Out : Type) (n : ℕ) (δ : ℝ≥0∞) (S : Capped Ω K (Fin 9) St In Out 6) (π : Worlds (Fin 9) W)
    (A : K → W → List (Option (Seen Out 6)) → In) (quiet : In), S.Short (6000 ^ 2) 68 48000 → Fair S.chal →
    (∀ c ∈ S.chal.support, c ∈ Ball 49) → (∀ i, (S.lone π A quiet n i).toOuterMeasure {x | x < 7456541} ≤ δ) →
    15 / 16 ≤ S.win π A n (average 49) (2 ^ 26) + 9 * δ
end LowerBounds.Copies
