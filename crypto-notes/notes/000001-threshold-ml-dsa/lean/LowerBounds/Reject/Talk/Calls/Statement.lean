import LowerBounds.Reject.Talk.Statement
import Mathlib.Probability.ProductMeasure
/-! # Talk with calls to ideal functionalities

The plain protocols of `LowerBounds.Reject.Talk` only send messages. Here they may also make *calls*. A call is one instance
of an ideal functionality, with coins and memory of its own and countable outputs. Its parties are those that give it
a value or get one from it. A call only helps the test: it may read states, and it owns no key part and no piece. All parties
follow the protocol. The proof is key-free and statistical as before. For each party `j` in turn, it simulates `j`'s
response and all that the other parties see of a pass: the messages and each output to a party other than `j`.

* `FixedGraph`: join two parties if both take part in the same call, in one run or in two different runs. Each set `I` of parties with no
  edge inside pays the price of local tests, one factor for each member.
* `FixedGraphSize`: the same in terms of the size of `I` and its share `β` of the nonce's variance, which is `|I| / T` for
  equal pieces and at most 1 for any split.
* `ChosenCalls`: let the messages fix which calls run and who takes part. If each passing run leaves one of `N` sets of
  one size in which no call has two parties, the bound grows by a factor `N` at most. The sets may vary with the data,
  so `N = 1` is the case of a graph that varies with the data.
* `Attempts17`: the counts at 17 parties, with an opened commitment, at the reference widths or narrower.

The reason: fix what the parties outside `I` hold. A call has at most one party in `I`, which can run it on coins of its
own. What the parties outside `I` see is then the transcript of a plain protocol among `I`.

**The model.** The log has one entry for each turn, and each entry names its recipient, so the order of turns is
public. A party or a call that stays silent in a turn gives an agreed empty value. At each turn a call may read all
that a set of parties hold and have seen, which covers every value that they could give it. That set may hold all
earlier parties of the call, which covers its memory. An output to the coordinator is public, since the coordinator is
in each coalition. The calls are countably many. Dealt or preprocessed secrets, such as oblivious transfers or triples,
count as calls of each attempt that uses them, and all who receive a part are parties.

**How far the bounds reach.** They weaken fast as calls join more parties. On a complete graph only single parties have
no edge inside, and `FixedGraph` gives about 1.9 attempts at 17 parties. For calls that the run chooses, the sets
that eight fixed pairs leave give about 20 attempts at three pairs and 4.5 at four on equal pieces, and on any split 5
and nothing. Other families of sets give more.

**What lies outside.** A call that owns a key part or a piece of the nonce is outside, and it can beat the counts on
equal pieces. Let each of eight fixed pairs run a call that owns one hard key part and one piece. The 17 parties then
act as nine, and local tests at nine pass at least once in 250 attempts, against the 340 for eight pairs below. `LowerBounds.Reject.Talk.Calls.Held`
treats such calls and holds this example. The other limits are these. The data are independent of the states. The log
leaves out the commitments and their openings, no message or call reads another party's opening or the public key
except through the challenge, hashes enter as ideal boxes, and the random oracle and computational proofs are not
covered. Values are real and Gaussian, key parts are independent, exactly `T` parties sign and all but one are in the
coalition, the pieces are drawn once with a fixed split of the variance, and the widths and the hardness of key parts
are premises. The claims bound one attempt on fresh states. -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State Weights level gain discount)
open scoped ENNReal

/-- A log, the newest entry first. An entry names its recipient (`none` if it is public) and holds its value, or `none`
where the reader of the log does not see the value. -/
abbrev Log (T : ℕ) (Msg : Type) := List (Option (Fin T) × Option Msg)

/-- What the parties in `S` see of a log: the public values and the outputs to a party in `S`. So `see ∅` is the public
part. -/
def see {T : ℕ} {Msg : Type} (S : Finset (Fin T)) (l : Log T Msg) : Log T Msg :=
  l.map fun e => (e.1, if ∀ i ∈ e.1, i ∈ S then e.2 else none)

/-- One turn: party `j` sends a message, or call `c` reads the parties in `S` and gives an output to `o`, in public if `o = none`. -/
inductive Turn (T : ℕ) (C : Type)
  | say (j : Fin T)
  | out (c : C) (S : Finset (Fin T)) (o : Option (Fin T))

/-- A protocol with messages and calls. The type `C` names the calls. -/
structure Calls (T R n J : ℕ) (D Ω Msg C Γ : Type) [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Γ]
    extends Setting T R n J D Ω where
  /-- The distribution of the coins of call `c`. -/
  tape : C → Measure Γ
  /-- The next turn, given the data and the public part of the log. The value `none` ends the protocol. -/
  next : D → Log T Msg → Option (Turn T C)
  /-- The message that party `j` sends, given the data, what it has seen and what it holds. -/
  send : Fin T → D → Log T Msg → Hold R n Ω → Msg
  /-- The output of call `c`, given the data, what the parties in `S` have seen and hold, and the coins of `c`. -/
  answer : C → (S : Finset (Fin T)) → D → Log T Msg → (S → Hold R n Ω) → Γ → Msg
  /-- The outcome that the public part of a finished log states: a pass with challenge `k`, or a rejection. -/
  verdict : D → Log T Msg → Option (Fin J)

namespace Calls
variable {T R n J : ℕ} {D Ω Msg C Γ : Type} [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Γ]
  (P : Calls T R n J D Ω Msg C Γ)

/-- The setting is sound, the calls' coins have probability distributions, and the protocol is measurable. -/
def Ok : Prop :=
  P.toSetting.Ok ∧ (∀ c, IsProbabilityMeasure (P.tape c)) ∧ (∀ l a, MeasurableSet {d | P.next d l = a}) ∧
    (∀ l a, MeasurableSet {d | P.verdict d l = a}) ∧
    (∀ j l m, MeasurableSet {p : D × Hold R n Ω | P.send j p.1 l p.2 = m}) ∧
    ∀ c (S : Finset (Fin T)) l m, MeasurableSet {p : D × (S → Hold R n Ω) × Γ | P.answer c S p.1 l p.2.1 p.2.2 = m}

/-- The coins of all calls, independent of each other and of all else. -/
def tapes : Measure (C → Γ) := Measure.infinitePi P.tape

/-- The log after `t` turns, when party `i` holds `x i` and call `c` has the coins `γ c`. -/
def run (d : D) (x : Fin T → Hold R n Ω) (γ : C → Γ) : ℕ → Log T Msg
  | 0 => []
  | t + 1 => match P.next d (see ∅ (run d x γ t)) with
    | none => run d x γ t
    | some (.say j) => (none, some (P.send j d (see {j} (run d x γ t)) (x j))) :: run d x γ t
    | some (.out c S o) => (o, some (P.answer c S d (see S (run d x γ t)) (S.restrict x) (γ c))) :: run d x γ t

/-- The protocol ends with the log `l`, which passes with challenge `k`. -/
def Passes (d : D) (x : Fin T → Hold R n Ω) (γ : C → Γ) (l : Log T Msg) (k : Fin J) : Prop :=
  (∃ t, P.run d x γ t = l) ∧ P.next d (see ∅ l) = none ∧ P.verdict d (see ∅ l) = some k

/-- The chance that an attempt passes. -/
def pass : ℝ≥0∞ := ∫⁻ d, P.play.prod P.tapes {p | ∃ l k, P.Passes d p.1 p.2 l k} ∂P.data

/-- The chance, over `j`'s coins and the coins of all calls, of a pass in which the parties other than `j` see `v`, when
`j`'s state is `s` and the others hold `x`. -/
def chance (j : Fin T) (d : D) (x : Fin T → Hold R n Ω) (v : Log T Msg) (k : Fin J) (s : State R n) : ℝ≥0∞ :=
  (P.coins j).prod P.tapes {p | ∃ l, P.Passes d (update x j (s, p.1)) p.2 l k ∧ see {j}ᶜ l = v}

/-- The proof simulates what the coalition of all but one party sees on a pass, and that party's response. -/
def KeyFree (ε : ℝ) : Prop := P.toSetting.KeyFree P.chance P.pass ε

/-- Party `i` takes part in call `c` along the log `l`: at some turn of `l`, the call reads `i` or gives it an output. -/
def Takes (d : D) (l : Log T Msg) (c : C) (i : Fin T) : Prop :=
  ∃ l' S o, l' <:+ l ∧ P.next d (see ∅ l') = some (.out c S o) ∧ (i ∈ S ∨ o = some i)

/-- No call has two parties in `I` along the log `l`. -/
def Apart (d : D) (l : Log T Msg) (I : Finset (Fin T)) : Prop :=
  ∀ c, ∀ i ∈ I, ∀ j ∈ I, P.Takes d l c i → P.Takes d l c j → i = j

/-- Party `i` is a party of call `c`: it takes part in `c` in some run. -/
def Party (c : C) (i : Fin T) : Prop := ∃ d x γ t, P.Takes d (P.run d x γ t) c i

/-- The set `I` has no edge inside: no call has two members of `I` among its parties. -/
def NoEdge (I : Finset (Fin T)) : Prop := ∀ c, ∀ i ∈ I, ∀ j ∈ I, P.Party c i → P.Party c j → i = j

/-- Each passing run leaves one of the sets `I d 0, …, I d (N - 1)` in which no call has two parties. -/
def Leaves {N : ℕ} (I : D → Fin N → Finset (Fin T)) : Prop :=
  ∀ d x γ l k, P.Passes d x γ l k → ∃ a, P.Apart d l (I d a)

/-- The calls of each passing run join at most `m` pairs of parties, as `m` calls of two parties do. The run may choose
the pairs. -/
def FewPairs (m : ℕ) : Prop :=
  ∀ d x γ l k, P.Passes d x γ l k → ∃ E : Finset (Fin T × Fin T), #E ≤ m ∧
    ∀ c i j, i < j → P.Takes d l c i → P.Takes d l c j → (i, j) ∈ E

/-- A bound on the fraction that party `j` keeps, `e^(-κ) (κ² I_j / L²)^(κ/2)`, where `I_j` is its weighted share of the nonce's
variance over `discount · b₀²`, which bounds the mean of one over the shift's variance. -/
def kept (τ b₀ K κ : ℝ) (w : Fin R → ℝ) (j : Fin T) : ℝ :=
  exp (-κ) * (κ ^ 2 * ((∑ r, w r * P.share j r) / (discount n τ w * b₀ ^ 2)) / level K ^ 2) ^ (κ / 2)

/-- The premises that all claims share: those of `Talk.LowerBound`, with `x = gain ε K < 1`. -/
def Premises (τ ε b₀ K κ : ℝ) (w : Fin R → ℝ) : Prop :=
  P.Ok ∧ P.gauss.PiecesOk ∧ 0 < τ ∧ P.ChallengesOk τ ∧ Weights n τ w ∧ P.gauss.Wide τ w b₀ ∧ 0 < ε ∧ P.KeyFree ε ∧
    0 < K ∧ gain ε K < 1 ∧ 0 ≤ κ ∧ κ ≤ 2

end Calls

/-- **A fixed graph of calls.** If `I` has no edge inside and `|I| x < 1`, an attempt passes with chance at most
`∏_{j ∈ I} (kept j / (1 - x)) / (1 - |I| x)`. -/
def FixedGraph : Prop :=
  ∀ (T R n : ℕ) (D Ω Msg C Γ : Type) [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Γ] [Countable Msg]
    [Countable C] (P : Calls T R n 1 D Ω Msg C Γ) (τ ε b₀ K κ : ℝ) (w : Fin R → ℝ) (I : Finset (Fin T)),
    P.Premises τ ε b₀ K κ w → b₀ ≠ 0 → P.NoEdge I → #I * gain ε K < 1 →
    P.pass ≤ ENNReal.ofReal ((∏ j ∈ I, P.kept τ b₀ K κ w j / (1 - gain ε K)) / (1 - #I * gain ε K))

/-- **The same by size.** Let the members of `I` hold at most the fraction `β` of the variance on each polynomial, and
take `κ` up to `level K · √(discount · |I| / β) · b₀`. For equal pieces `β = |I| / T`, which gives the `κ` of all `T`
parties. For any split `β = 1`, which gives `Talk.LowerBound` with `|I|` in place of `T`. -/
def FixedGraphSize : Prop :=
  ∀ (T R n : ℕ) (D Ω Msg C Γ : Type) [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Γ] [Countable Msg]
    [Countable C] (P : Calls T R n 1 D Ω Msg C Γ) (τ ε b₀ K κ β : ℝ) (w : Fin R → ℝ) (I : Finset (Fin T)),
    P.Premises τ ε b₀ K κ w → P.NoEdge I → #I * gain ε K < 1 → (∀ r, ∑ j ∈ I, P.share j r ≤ β) →
    κ ≤ level K * √(discount n τ w * (#I / β)) * b₀ →
    P.pass ≤ ENNReal.ofReal ((exp (-κ) / (1 - gain ε K)) ^ #I / (1 - #I * gain ε K))

/-- **Calls that the transcript chooses.** Take `N` sets of size `s`, which may vary with the data, each with at most the
fraction `β` of the variance, such that each passing run leaves one of them in which no call has two parties. With `J`
challenges for one nonce, an attempt passes with chance at most `N J (e^(-κ) / (1 - x))^s / (1 - T x)`. -/
def ChosenCalls : Prop :=
  ∀ (T R n J N s : ℕ) (D Ω Msg C Γ : Type) [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Γ] [Countable Msg]
    [Countable C] (P : Calls T R n J D Ω Msg C Γ) (τ ε b₀ K κ β : ℝ) (w : Fin R → ℝ) (I : D → Fin N → Finset (Fin T)),
    P.Premises τ ε b₀ K κ w → P.Leaves I → T * gain ε K < 1 → (∀ d a, #(I d a) = s) →
    (∀ d a r, ∑ j ∈ I d a, P.share j r ≤ β) → κ ≤ level K * √(discount n τ w * (s / β)) * b₀ →
    P.pass ≤ ENNReal.ofReal (N * J * ((exp (-κ) / (1 - gain ε K)) ^ s / (1 - T * gain ε K)))

/-- **The counts at 17 parties**, in ML-DSA-65's setting with an opened commitment, at the reference widths and an error
of `2^-64` for each accepted response, for calls that own no key part and no piece. A count `N` means that one attempt
on fresh states passes with chance at most `1 / N`. On equal pieces (none holds more than 1/17 of the variance), a set
with no edge inside gives 31,500 at size 16 (one fixed pair), 340 at size 9 (eight fixed pairs) and 178 at size 8, and
calls that the run chooses give 2,000 if they join one pair and 155 if they join two. On any split the counts are 137
at size 10, and 1,100 and 52 for chosen calls. -/
def Attempts17 : Prop :=
  ∀ (D Ω Msg C Γ : Type) [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Γ] [Countable Msg] [Countable C]
    (P : Calls 17 11 256 1 D Ω Msg C Γ), P.Ok → Mldsa65 P.toSetting → P.KeyFree (1 / 2 ^ 64) →
    ((∀ j r, P.share j r ≤ 1 / 17) →
      (∀ I, P.NoEdge I → (16 ≤ #I → P.pass ≤ 1 / 31500) ∧ (9 ≤ #I → P.pass ≤ 1 / 340) ∧ (8 ≤ #I → P.pass ≤ 1 / 178)) ∧
      (P.FewPairs 1 → P.pass ≤ 1 / 2000) ∧ (P.FewPairs 2 → P.pass ≤ 1 / 155)) ∧
    (∀ I, P.NoEdge I → 10 ≤ #I → P.pass ≤ 1 / 137) ∧
    (P.FewPairs 1 → P.pass ≤ 1 / 1100) ∧ (P.FewPairs 2 → P.pass ≤ 1 / 52)

end LowerBounds.Reject.Talk
