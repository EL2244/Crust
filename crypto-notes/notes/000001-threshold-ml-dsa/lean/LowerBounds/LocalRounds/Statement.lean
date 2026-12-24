import Common.Dist
/-! # Rounds of local tests: bytes in the second round, and attempts against rounds

Two bounds of `proofs/lower-bounds/local-rounds.md` on designs in which each signer tests its own piece of the nonce. Neither reads
a hash, a lattice or a parameter of ML-DSA. They are counts on ideal draws.

* `ClaimBytes` is Theorem K1: a signer that sends one message must send about `H'` bits for each attempt that may sign.
  `ClaimTable` gives the second line of Table K1 and four figures beside it.
* `ClaimBlocks` is Lemma K2, and `ClaimLines` is the same bound on cost plus `μ` times rounds. `ClaimAttempts` gives the
  attempts for a mean of rounds in closed form, with the seven figures below the lemma.

**The model of K1.** All values are discrete. `σ` holds the public values, all parts of the key and all strings that two parties
share, so `H` is read given all of these. The coordinator reads `σ`, the message of the signer and the states of all other parties,
which hold its own coins and fix all other messages. That the signer's state is independent of these states, given `σ`, is the
shape of `Design.run`. The other conditions (I1) to (I3) are premises. Pieces are ideal draws: a piece that a seed fixes has `H` at
most the length of the seed.

**The model of K2.** An attempt has an outcome, which fixes whether it hits and what an eager answer costs. Outcomes are
independent and alike. A request may read all outcomes of attempts that were revealed two or more rounds before, and nothing
of later ones: neither the verdict nor the cost of an answer. An answer that leaves after the verdict could have shown is
allowed, also on a known hit, at the cost of an eager answer. A schedule starts with no attempt, so an attempt serves one message.
By the shape of the model no attempt signs in the round that reveals it, which gives the floor of two rounds, eager and called
attempts share one `p`, and costs add up by attempt.

**What lies outside.** That any design of proofs/lower-bounds/local-rounds.md lies in either class. For K1 this takes the step from seeds to draws (a random
oracle and a hidden seed), a good matrix and second parts read modulo `q`, for which `Fixes` and `Rare` have no slack, and the values
of `H`, `ε_H` and `π` on a row. Pieces from shared strings or a dealer have a smaller `H` or none. Also outside: that another short
response solves MSIS, bits that leave ahead of the message, the paragraph on delays, and the last two lines of Table K1. For K2:
rules that read what shows with the point (admission, the verifier's share, a rank on the pick), which can beat all blocks; caps on
answers across attempts; stocks that serve several messages; two stages; and that the figures of `ClaimAttempts` are met as `p`
falls to 0. Proposition K3, Table K2 and sections 3 to 5 are not in Lean. -/
noncomputable section
namespace LowerBounds.LocalRounds
open Common Finset
open scoped Classical ENNReal NNReal

/-- The chance of an event. -/
def chance {α : Type} (p : PMF α) (E : α → Prop) : ℝ := (p.toOuterMeasure {a | E a}).toReal

/-! ## Two rounds carry many responses -/

/-- One signer `h` on `n` attempts, beside a coordinator that holds all other states. -/
structure Design (n : ℕ) where
  /-- The values `σ`, a piece of `h`, the private coins of `h`, the states of all others, and responses. -/
  (Pub Piece Coins Rest Z : Type)
  [group : AddCommGroup Z]
  pub : PMF Pub
  pieces : Pub → PMF (Fin n → Piece)
  coins : Pub → (Fin n → Piece) → PMF Coins
  rest : Pub → PMF Rest
  /-- The first part of a piece. -/
  first : Piece → Z
  /-- The sum of the first parts of the other signers' pieces. -/
  others : Pub → Rest → Fin n → Z
  /-- The sum of `c_j s_1` and the value that `σ` and `j` fix. -/
  known : Pub → Fin n → Z
  /-- The string that `h` sends. -/
  msg : Pub → (Fin n → Piece) → Coins → List Bool
  /-- The pairs `(j, z)` that the coordinator names. -/
  names : Pub → List Bool → Rest → Finset (Fin n × Z)
  /-- The events `B_j`. -/
  B : Pub → (Fin n → Piece) → Coins → Rest → Fin n → Prop

namespace Design
attribute [instance] group
variable {n : ℕ} (D : Design n)

/-- The values of one run. -/
structure Run where
  σ : D.Pub
  x : Fin n → D.Piece
  c : D.Coins
  r : D.Rest

/-- Given `σ`, the state of `h` and the states of the others are drawn apart. -/
def run : PMF D.Run := do
  let σ ← D.pub
  let x ← D.pieces σ
  let c ← D.coins σ x
  let r ← D.rest σ
  pure ⟨σ, x, c, r⟩

/-- The distribution of the piece on attempt `j`, given `σ`. -/
def piece (σ : D.Pub) (j : Fin n) : PMF D.Piece := (D.pieces σ).map (· j)

/-- (I1) Given `σ`, pieces on different attempts are independent. -/
def Apart : Prop := ∀ σ, D.pieces σ = each n (D.piece σ)
/-- (I1) Off a chance `ε`, a piece has a mass of at most `2^-H` given `σ`. -/
def Light (H ε : ℝ) : Prop := ∀ j, chance D.run (fun w => 2 ^ (-H) < (D.piece w.σ j (w.x j)).toReal) ≤ ε
/-- (I1) The first part and `σ` fix a piece. -/
def Fixes : Prop := ∀ σ j, Set.InjOn D.first (D.piece σ j).support
/-- (I2) Given `σ`, no string of `h` is a proper prefix of another. -/
def PrefixFree : Prop := ∀ σ x c x' c', D.msg σ x c <+: D.msg σ x' c' → D.msg σ x c = D.msg σ x' c'
/-- (I3) The coordinator names at most `2^256` pairs. -/
def Few : Prop := ∀ σ m r, #(D.names σ m r) ≤ 2 ^ 256
/-- (I3) Given `σ` and all that `h` holds, the events `B_j` are independent and have chance at most `π`. -/
def Rare (π : ℝ) : Prop :=
  ∀ σ x c, (∀ j, chance (D.rest σ) (D.B σ x c · j) ≤ π) ∧
    ∀ J : Finset (Fin n), chance (D.rest σ) (fun r => ∀ j ∈ J, D.B σ x c r j) = ∏ j ∈ J, chance (D.rest σ) (D.B σ x c · j)

/-- The class (I1) to (I3). -/
def InClass (H ε π : ℝ) : Prop := D.Apart ∧ D.Light H ε ∧ D.Fixes ∧ D.PrefixFree ∧ D.Few ∧ D.Rare π

/-- The coordinator signs: a named pair holds the true sum, and its event holds. -/
def Signs (w : D.Run) : Prop :=
  ∃ p ∈ D.names w.σ (D.msg w.σ w.x w.c) w.r,
    p.2 = D.first (w.x p.1) + D.others w.σ w.r p.1 + D.known w.σ p.1 ∧ D.B w.σ w.x w.c w.r p.1

/-- The mean length of the string, in bits. -/
def bits : ℝ≥0∞ := mean D.run fun w => (D.msg w.σ w.x w.c).length

end Design

/-- The number `H' = H - 320 - log₂ n`. -/
def net (H : ℝ) (n : ℕ) : ℝ := H - 320 - Real.logb 2 n

/-- The bound of Theorem K1 at a mean length of `b` bits. -/
def bound (n : ℕ) (H ε π b : ℝ) : ℝ := 1 - (1 - π) ^ ((b + 64) / net H n) + n * ε + (n + 1) / 2 ^ 64

/-- **Theorem K1.** -/
def ClaimBytes : Prop :=
  ∀ (n : ℕ) (D : Design n) (H ε π : ℝ), D.InClass H ε π → π ∈ Set.Icc 0 1 → 0 < net H n → D.bits ≠ ⊤ →
    chance D.run D.Signs ≤ bound n H ε π D.bits.toReal

/-- A design on `n` attempts whose pieces keep `H` bytes off a chance `2^-64`, and whose events `B_j` have chance at most `(1.001 / M)^k`,
as beside `k` other signers, sends at least `kB` thousand bytes in the mean if it signs with chance `s`. -/
def Sends (n H k : ℕ) (M s : ℝ) (kB : ℕ) : Prop :=
  ∀ D : Design n, D.InClass (8 * H) (1 / 2 ^ 64) ((1.001 / M) ^ k) → s ≤ chance D.run D.Signs → 8000 * kB ≤ D.bits

/-- **Table K1**, second line, for 17, 18, 19, 21 and 25 signers in the format of ML-DSA-87, with `H` and `M` rounded down. Then the
first column at the printed `M = 1.237`, which proofs/lower-bounds/local-rounds.md marks as estimated, and beside 15 other signers, where only this arithmetic
is proved. Last the row on ML-DSA-65, on 8,192 attempts at `M = 1.484`, rounded down from the printed 1.4845. All values of `H` and `M`
are premises. -/
def ClaimTable : Prop :=
  (∀ r ∈ ([(17, 1743, 1.2944, 71, 274), (18, 1715, 1.2051, 26, 102), (19, 1690, 1.1674, 17, 67), (21, 1624, 1.1364, 13, 51),
      (25, 1562, 1.1061, 11, 42), (17, 1743, 1.237, 34, 131)] : List (ℕ × ℕ × ℝ × ℕ × ℕ)),
    Sends 4096 r.2.1 (r.1 - 1) r.2.2.1 0.5 r.2.2.2.1 ∧ Sends 4096 r.2.1 (r.1 - 1) r.2.2.1 0.93 r.2.2.2.2) ∧
  Sends 4096 1743 15 1.2944 0.93 211 ∧ Sends 8192 1209 16 1.484 0.93 1600

/-! ## Attempts against rounds -/

/-- Outcomes of attempts, and prices. -/
structure Prices (O : Type) where
  draw : PMF O
  hit : O → Prop
  /-- The cost of an eager answer. -/
  eager : O → ℝ≥0
  /-- The cost `β` of an attempt. -/
  attempt : ℝ≥0
  /-- The cost `β_c` of a call. -/
  call : ℝ≥0

/-- At the start of a round: the outcomes of the attempts that were revealed two or more rounds ago, and of those of the last
round. Attempts are numbered in the order in which they were revealed. -/
structure State (O : Type) where
  old : List O
  new : List O

/-- The request of a round: how many attempts it reveals, which it answers eagerly, and which it calls. -/
structure Request where
  reveal : ℕ
  eager : Finset ℕ
  call : Finset ℕ

/-- A schedule with fixed coins names the request of each round, and round `r + 1` has the number `r`. -/
abbrev Schedule (O : Type) := ℕ → State O → Request

/-- Requests read earlier reports only, and these tell nothing on the attempts of the last round. The old outcomes fix all
earlier requests, so the schedule knows them. -/
def Blind {O : Type} (S : Schedule O) : Prop := ∀ r s s', s.old = s'.old → S r s = S r s'

namespace Prices
variable {O : Type} (X : Prices O)

/-- The round signs: an eager answer on a revealed attempt hits, or a call on an old attempt does. -/
def Signs (s : State O) (q : Request) : Prop :=
  (∃ k ∈ q.eager, ∃ o, (s.old ++ s.new)[k]? = some o ∧ X.hit o) ∨ ∃ k ∈ q.call, ∃ o, s.old[k]? = some o ∧ X.hit o

/-- The cost of the round. -/
def spent (s : State O) (q : Request) : ℝ≥0 :=
  X.attempt * q.reveal + ∑ k ∈ q.eager, ((s.old ++ s.new)[k]?).elim 0 X.eager + X.call * #q.call

/-- The state at the start of round `r + 1`, or `none` once a round has signed. -/
def state (S : Schedule O) : ℕ → PMF (Option (State O))
  | 0 => pure (some ⟨[], []⟩)
  | r + 1 => (state S r).bind fun
    | none => pure none
    | some s => if X.Signs s (S r s) then pure none else
        (each (S r s).reveal fun _ => X.draw).map fun v => some ⟨s.old ++ s.new, List.ofFn v⟩

/-- The mean number of rounds, up to and with the one that signs, over the coins of the schedule. -/
def rounds {Ω : Type} (coins : PMF Ω) (S : Ω → Schedule O) : ℝ≥0∞ :=
  mean coins fun ω => ∑' r, mean (X.state (S ω) r) fun s => s.elim 0 fun _ => 1

/-- The mean cost of these rounds. -/
def cost {Ω : Type} (coins : PMF Ω) (S : Ω → Schedule O) : ℝ≥0∞ :=
  mean coins fun ω => ∑' r, mean (X.state (S ω) r) fun s => s.elim 0 fun s => X.spent s (S ω r s)

/-- The chance `p` of a hit. -/
def p : ℝ := chance X.draw X.hit
/-- The number `h_n`. -/
def h (n : ℕ) : ℝ := 1 - (1 - X.p) ^ n
/-- The mean cost `β_e` of an eager answer. -/
def meanEager : ℝ≥0∞ := mean X.draw fun o => X.eager o

/-- The point (rounds, cost) of blocks of `n` attempts with `n'` eager answers. -/
def point (n n' : ℕ) : ℝ × ℝ :=
  ((2 + X.h n - X.h n') / X.h n, (X.attempt * n + X.meanEager.toReal * n' + X.call * (X.h n - X.h n')) / X.h n)

/-- All these points. -/
def points : Set (ℝ × ℝ) := {y | ∃ n n', 1 ≤ n ∧ n' ≤ n ∧ y = X.point n n'}

/-- Hits occur, an eager answer costs at least `β_c` if it hits, and its mean cost is finite. -/
def Fit : Prop := 0 < X.p ∧ (∀ o, X.hit o → X.call ≤ X.eager o) ∧ X.meanEager ≠ ⊤

end Prices

/-- **Lemma K2.** Finite means of rounds and cost lie on or over the lower convex hull of the points. -/
def ClaimBlocks : Prop :=
  ∀ (O Ω : Type) (X : Prices O) (coins : PMF Ω) (S : Ω → Schedule O), X.Fit → (∀ ω, Blind (S ω)) →
    X.rounds coins S ≠ ⊤ → X.cost coins S ≠ ⊤ →
    ((X.rounds coins S).toReal, (X.cost coins S).toReal) ∈ closure {z | ∃ y ∈ convexHull ℝ X.points, y ≤ z}

/-- **Lemma K2, line by line.** No schedule with a finite mean of rounds has less cost plus `μ` times rounds than all blocks. -/
def ClaimLines : Prop :=
  ∀ (O Ω : Type) (X : Prices O) (coins : PMF Ω) (S : Ω → Schedule O) (μ : ℝ≥0) (J : ℝ), X.Fit → (∀ ω, Blind (S ω)) →
    X.rounds coins S ≠ ⊤ → (∀ y ∈ X.points, J ≤ y.2 + μ * y.1) → .ofReal J ≤ X.cost coins S + μ * X.rounds coins S

/-- The number `(x / 2) ln(x / (x - 2))`. -/
def least (x : ℝ) : ℝ := x / 2 * Real.log (x / (x - 2))

/-- **Attempts for a mean of rounds.** Count attempts alone. At a mean of at most `R` rounds each schedule reveals at least
`least R` over `-ln(1 - p)` attempts in the mean, and `least (R - 1)` over it with accept bits first, where no answer is eager. The printed
figures are these numbers, rounded to the nearest at two places, so a printed figure over `p` is not itself a proved floor. -/
def ClaimAttempts : Prop :=
  (∀ (O Ω : Type) (X : Prices O) (coins : PMF Ω) (S : Ω → Schedule O) (R : ℝ), 0 < X.p → X.p < 1 → X.attempt = 1 →
    X.call = 0 → (∀ o, X.eager o = 0) → (∀ ω, Blind (S ω)) → X.rounds coins S ≤ .ofReal R →
    (2 < R → .ofReal (least R / -Real.log (1 - X.p)) ≤ X.cost coins S) ∧
    (3 < R → (∀ ω r s, (S ω r s).eager = ∅) → .ofReal (least (R - 1) / -Real.log (1 - X.p)) ≤ X.cost coins S)) ∧
  (∀ r ∈ ([(3.2, 2.64), (3.5, 2.01), (4, 1.65), (5, 1.39), (8, 1.18)] : List (ℝ × ℝ)), |least (r.1 - 1) - r.2| ≤ 0.005) ∧
  ∀ r ∈ ([(2.15, 2.86), (2.5, 2.01)] : List (ℝ × ℝ)), |least r.1 - r.2| ≤ 0.005

end LowerBounds.LocalRounds
