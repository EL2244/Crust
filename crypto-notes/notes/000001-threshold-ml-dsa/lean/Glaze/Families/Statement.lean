import Glaze.Samples.Statement
import Quantum.Statement.Rules

/-!
# Families of known columns, against quantum queries

An honest verifier holds secret digits, one for each column toward each corrupt prover, and tests read them
(`Lasting.Statement.Columns`). An adversary searches a table for a value that is rare for some family `J` of columns, and
tries to make just these columns known. This file holds Lemma 3 (b) of proofs/glaze-lasting-quantum.md, on the lasting key against quantum queries, in the form
on rows: such an adversary wins with chance at most `φ_q sr(ε)`.

What the model takes and leaves.
* Corruption is static. There are `m` honest parties, `R` stores (started set-ups) and `f = T - 1` provers. A *pair* is a
  party, a store and a prover. Digits are uniform and independent across pairs and columns. This is a premise of the model, which that file takes from ideal transfers (Lemma 4 there).
* A test names one set of digits for each column of a pair, and passes if each digit lies in its set. This is the form on
  rows. Tests run one after another, a failure marks at once, and a mark stays.
* The *player* is the adversary with all honest code but the tests. For Lemma 3 there it also holds the compressed database of the hash on sums. It reads digits
  through verdicts, and it may read all digits of a marked pair, which covers the call of an
  honest party on its own input after a failed test. That a run reads no more is part (a) of Lemma 3 there.
* The game does not check a pass. The player sends it at any time and picks the provers, which only helps the player.
* Values of the table are independent, and the answers of all oracles lie in countable types. The rare sets read the point,
  data that are drawn at the start and other oracles. They read no digit and no message. Step 7b in section 4 there gets this form by indexing fresh cells with
  what the game knows at their fresh start.
* For the empty family all stores have one rare set at each point. The bound is false without this. Where points name their
  store, let each store read the set of the store that the point names, which only helps the player (`Witness.named_bound`).
* The counts of queries, layers and calls are those of the whole player, with honest code and calls of other oracles. Tables
  that the player gets whole in the data cost no call.
* Not in Lean: part (a) of Lemma 3 and Lemma 4 there, the step from ideal transfers to uniform digits, the cost of a fresh start, the terms for extraction and
  binding, the rare sets of the later
  steps, tests on samples, failed tests that leave no mark, any game of sessions and adaptive corruption.
-/

noncomputable section

namespace Glaze.Families

open Common Finset Glaze.Lasting
open scoped Classical ENNReal

/-! ## The game that draws no digit on `J` -/

section
variable {Pair Col Digit : Type}

/-- One test as in `step`, but a column of `J` fits if the set of the test meets the digits `G` that fit so far. -/
def stepOff (J : Pair → Finset Col) (σ : List Bool → Test Pair Col Digit) (Δ : Pair → Col → Digit)
    (s : State Pair Col Digit) : State Pair Col Digit :=
  let t := σ s.verdicts
  if t.pair ∈ s.marked then ⟨false :: s.verdicts, s.marked, s.fits⟩
  else if ∀ c, if c ∈ J t.pair then (s.fits t.pair c ∩ t.pass c).Nonempty else Δ t.pair c ∈ t.pass c then
    ⟨true :: s.verdicts, s.marked, Function.update s.fits t.pair fun c => s.fits t.pair c ∩ t.pass c⟩
  else ⟨false :: s.verdicts, insert t.pair s.marked, s.fits⟩

end

/-- **The mass of a history.** The game with `stepOff` reads no digit on `J`. Take a state `s` (verdicts, marks and sets
`G`) in which no pair that `J` meets is marked. Its chance after `t` tests is its chance in that game times `∏ |G| 2^-b`
over `J`, which is `2^(-b |J|)` if all columns of `J` are known. The game with `stepOff` goes on after a failure, and such a state follows no such failure. This
is the classical core of the step, for strategies that read
verdicts alone. The proof of `FamilyClaim` makes the same step for all players and does not rest on this claim. -/
def MassClaim : Prop :=
  ∀ (v f n b t : ℕ) (σ : Strategy v f n b) (J : Fin v × Fin f → Finset (Fin n)),
    let off (Δ : Digits v f n b) := (stepOff J σ Δ)^[t] start
    (∀ Δ Δ', (∀ p, ∀ c ∉ J p, Δ p c = Δ' p c) → off Δ = off Δ') ∧
    ∀ s, (∀ p, (J p).Nonempty → p ∉ s.marked) →
      chance (fun Δ : Digits v f n b => play σ Δ start t = s) =
        chance (off · = s) * ∏ p, ∏ c ∈ J p, (#(s.fits p c) / 2 ^ b : ℝ) ∧
      ((∀ p, J p ⊆ s.known p) → chance (fun Δ : Digits v f n b => play σ Δ start t = s) =
        chance (off · = s) / 2 ^ (b * ∑ p, #(J p)))

/-! ## The search beside the digits -/

/-- The counts of honest parties, stores, provers and columns, and the bits of a digit. -/
structure Size where
  (m R f n b : ℕ)

variable (N : Size) {W X Z : Type}

/-- A party, a store and a prover. -/
abbrev Size.Pair : Type := (Fin N.m × Fin N.R) × Fin N.f
/-- One digit for each column. -/
abbrev Size.Row : Type := Fin N.n → Fin (2 ^ N.b)
/-- A set of columns for each prover. -/
abbrev Size.Family : Type := Fin N.f → Finset (Fin N.n)

/-- `other` and `ask` call oracles, also in superposition. The rest are messages: `data` reads what was drawn at the start,
`look` is a recorded call of the party `h`, `test` is a test on digits, `show` asks for the digits of a marked pair, and
`pass` stands for a time at which `h` passes its column tests toward the provers `S` on the store `r`. -/
inductive Move (Z X : Type)
  | other (z : Z) | ask (x : X) | data | look (h : Fin N.m) (x : X) | test (t : Test N.Pair (Fin N.n) (Fin (2 ^ N.b)))
  | «show» (p : N.Pair) | pass (h : Fin N.m) (r : Fin N.R) (S : Finset (Fin N.f))

/-- The type of each answer. -/
abbrev Move.Reply (W : Type) (V : Z → Type) (Y : X → Type) : Move N Z X → Type
  | .other z => V z | .ask x | .look _ x => Y x | .data => W | .test _ => Bool | .show _ => Option N.Row | .pass .. => Unit

/-- The calls of oracles. -/
abbrev Move.oracle : Move N Z X → Bool := fun c => c matches .other _ | .ask _
/-- The recorded calls. -/
abbrev Move.looks : Move N Z X → Bool := (· matches .look ..)

/-- The data `ω`, the other oracles `ν` and the table `μ`, as in the game Search. Each party, store and family name a rare set
at each point. -/
structure Table (W : Type) (V : Z → Type) (Y : X → Type) where
  (ω : PMF W) (ν : (z : Z) → PMF (V z)) (μ : (x : X) → PMF (Y x))
  (rare : Fin N.m → Fin N.R → N.Family → W → (x : X) → Prog Z V (Set (Y x)))

variable {N} {V : Z → Type} {Y : X → Type}

/-- A recorded call: the party, the point and the value. -/
abbrev Record (N : Size) (Y : X → Type) : Type := Fin N.m × (x : X) × Y x

/-- The state of the tests, the recorded calls, and those that a later pass has joined with a store and a family. -/
structure Book (N : Size) (Y : X → Type) where
  tests : State N.Pair (Fin N.n) (Fin (2 ^ N.b))
  looks : List (Record N Y)
  joined : List ((Fin N.R × N.Family) × Record N Y)

/-- The answers under the data `w` and the digits `Δ`. A pass counts if no pair with a member of `S` is marked. It joins each
earlier record of `h` with the store and the family of the known columns. -/
def host (w : W) (Δ : N.Pair → N.Row) :
    (c : Move N Z X) → Book N Y → Prog (Z ⊕ X) (Search.Both V Y) (c.Reply N W V Y × Book N Y)
  | .other z, s => (·, s) <$> call (R := Search.Both V Y) (.inl z)
  | .ask x, s => (·, s) <$> call (R := Search.Both V Y) (.inr x)
  | .data, s => pure (w, s)
  | .look h x, s => (fun y => (y, { s with looks := (h, ⟨x, y⟩) :: s.looks })) <$> call (R := Search.Both V Y) (.inr x)
  | .test t, s => let s' := step (fun _ => t) Δ s.tests; pure (s'.verdicts.headD false, { s with tests := s' })
  | .show p, s => pure (if p ∈ s.tests.marked then some (Δ p) else none, s)
  | .pass h r S, s =>
    let J : N.Family := fun j => if j ∈ S then s.tests.known ((h, r), j) else ∅
    let mine := s.looks.filter (·.1 = h)
    pure ((), if ∀ j ∈ S, ((h, r), j) ∉ s.tests.marked then { s with joined := mine.map ((r, J), ·) ++ s.joined } else s)

namespace Table

variable (Γ : Table N W V Y)

/-- Each rare set has a share of at most `ε`. -/
def Rare (ε : ℝ) : Prop := ∀ h r J, Search.Game.Ok ⟨Γ.ω, Γ.ν, Γ.μ, Γ.rare h r J⟩ fun _ => .ofReal ε

/-- For the empty family the rare sets do not read the store. -/
def OneSet : Prop := ∀ h r r', Γ.rare h r (fun _ => ∅) = Γ.rare h r' fun _ => ∅

/-- The chance that some record holds a value that is rare for the store and family with which it is joined. The player may
depend on the digits here only so that a control can show what this gains. -/
def chanceWith (A : (N.Pair → N.Row) → Prog (Move N Z X) (Move.Reply N W V Y) Unit) : ℝ≥0∞ :=
  lazy (V := Search.Both V Y) (fun | .inl z => Γ.ν z | .inr x => Γ.μ x) (do
    let w ← sample Γ.ω; let Δ ← sample (unif _); let r ← (A Δ).serve (host w Δ) ⟨start, [], []⟩
    r.2.joined.anyM fun e => (fun B => decide (e.2.2.2 ∈ B)) <$> Search.others (Γ.rare e.2.1 e.1.1 e.1.2 w e.2.2.1))
    (fun _ => none) true

/-- The chance of a player that is fixed before the digits. -/
def chance (A : Prog (Move N Z X) (Move.Reply N W V Y) Unit) : ℝ≥0∞ := Γ.chanceWith fun _ => A

end Table

/-- The factor `φ_q = m (1 + R (ϑ^f - 1))`. -/
def Size.phi (N : Size) : ℝ := N.m * (1 + N.R * (theta N.n N.b ^ N.f - 1))

/-- **Lemma 3 (b) of proofs/glaze-lasting-quantum.md, from the rule Search.** Let the player make at most `l` recorded calls. Let no relay that passes a call of an
oracle on by one call and makes `l` calls of its own to the table, beside free calls of other oracles, win Search with more than `e`, on rare sets of mean share `ε`. Then the
chance is at most `φ_q e`. -/
def FamilyClaim : Prop :=
  ∀ (N : Size) (W X Z : Type) (V : Z → Type) (Y : X → Type) [∀ z, Countable (V z)] [∀ x, Countable (Y x)] (Γ : Table N W V Y)
    (A : Prog (Move N Z X) (Move.Reply N W V Y) Unit) (l : ℕ) (ε e : ℝ), Γ.Rare ε → Γ.OneSet →
    Law.Calls (Move.looks N) A l → Search.Resists (Move.oracle N) A 1 l ε e → Γ.chance A ≤ .ofReal (N.phi * e)

/-- The bound of Search for `n` classical calls and `q` calls in superposition, in `D` layers. -/
def sr (n D q ε : ℝ) : ℝ := (√(n * ε) + 2 * √(D * q * ε)) ^ 2

/-- **Lemma 3 (b) of proofs/glaze-lasting-quantum.md, for quantum and classical players.** The game answers each call of an oracle by one call, with no draw and
no change of state, so the chance of
a shadow is that of the quantum player. Take such a player with `q` queries in `d` layers, each a routine of `j` calls, with
`c` classical calls of oracles and `l` recorded calls. Its chance is at most `φ_q sr(ε)`. For a classical player with `q`
calls it is at most `φ_q (q + l) ε`. -/
def QuantumClaim : Prop :=
  ∀ (N : Size) (W X Z : Type) (V : Z → Type) (Y : X → Type) [∀ z, Countable (V z)] [∀ x, Countable (Y x)] (Γ : Table N W V Y),
    (∀ (w : W) Δ, Law.Pointwise (Move.oracle N) (fun _ => true) 1 (host (V := V) (Y := Y) w Δ)) ∧
    ∀ (l : ℕ) (ε : ℝ), Γ.Rare ε → Γ.OneSet →
    (∀ (A : Quantum.Attacker Unit (Move N Z X) (Move.Reply N W V Y) Unit) (j q d c : ℕ), A.Caps (Move.oracle N) j q d c →
      Law.Calls (Move.looks N) (A.shadow ()) l → Γ.chance (A.shadow ()) ≤ .ofReal (N.phi * sr (l + c) d (j * q) ε)) ∧
    ∀ A (q : ℕ), Law.Calls (Move.oracle N) A q → Law.Calls (Move.looks N) A l → Γ.chance A ≤ .ofReal (N.phi * ((q + l) * ε))

/-- **The figures** for 31 columns of 11 bits. At 17 of 25, `φ_q` is under `2^3.6` after one set-up and under `2^11.4` after at
most `2^10`. For at most 32 parties and `2^10` set-ups it is under `2^12.2`. Take 17 of 25, at most `2^10` set-ups, `2^128` calls in
superposition at depth `D`, `2^104` classical calls and the shares `P^-6` and `Q^-2` for the two hashes on rows, taken as inputs from section 2 of
proofs/glaze-lasting-quantum.md. Then the term is under `D 2^-121.3`, which is `2^-57.3` at `D = 2^64` and says nothing from `D = 2^121.3` on. Calls count
`j q`, so `2^128` counts the queries themselves, as Table 3 there does, at `j = 1` alone. -/
def Figures : Prop :=
  Size.phi ⟨9, 1, 16, 31, 11⟩ < 2 ^ (3.6 : ℝ) ∧ (∀ R ≤ 2 ^ 10, Size.phi ⟨9, R, 16, 31, 11⟩ < 2 ^ (11.4 : ℝ)) ∧
  (∀ k T R : ℕ, 1 ≤ T → T ≤ k → k ≤ 32 → R ≤ 2 ^ 10 → Size.phi ⟨k - T + 1, R, T - 1, 31, 11⟩ < 2 ^ (12.2 : ℝ)) ∧
  ∀ R ≤ 2 ^ 10, ∀ D : ℝ, 1 ≤ D → Size.phi ⟨9, R, 16, 31, 11⟩ *
    (sr (2 ^ 104) D (2 ^ 128) (1 / Samples.P ^ 6) + sr (2 ^ 104) D (2 ^ 128) (1 / Samples.Q ^ 2)) < D * 2 ^ (-121.3 : ℝ)

end Glaze.Families

end
