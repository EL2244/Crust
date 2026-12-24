import MoulinTracked.Statement.Lines
import Moulin.Statement.Rejection
/-! # The rejection theorem for signs shared along lines

This is the game of `Moulin.Rejection` for other nonce distributions. An environment names the shift and the test of
each attempt, and an accepted attempt shows `x + ν + ε`. There are three changes. A block has public signs, which are
uniform, drawn afresh for each block, and shown to the environment at the start. The number of attempts of a block, the
variance `σ_x²` and the variance of `ε` are parameters. The bound charges each block of the game, used or not, since the
environment may pick the blocks whose public signs suit it. Each draw of public signs is a block of the game, so two
blocks do not share a draw, and a block whose signs are drawn again after an abort counts as a new block.

Ideal here, as in Moulin: the signs are uniform, and `ε` is an exact normal vector. The environment is a classical
strategy of unbounded power, and it does not see the nonce when it names a shift.

Outside this theorem, as in Moulin: the opening of the commitment `w`, the rounding of the response, and the rest of the
dither, which must be wide enough for both once `ε` is taken out. That the test of the protocol is fair at these
variances is also outside it. -/
noncomputable section
namespace MoulinTracked.Rejection
open Common Finset MeasureTheory
open Moulin.Rejection (RealPair real dot Test Shown History)
open scoped ENNReal

/-- A nonce distribution. A block has a public part and a secret part, both uniform, and serves `m` attempts. -/
structure Source (Pub Sec : Type) (m : ℕ) where
  nonce : Pub → Sec → Fin m → Pair
  /-- `σ_x²` -/
  variance : ℝ
  /-- The normal part `ε` of the dither has variance `σ_x²/split`. -/
  split : ℝ
variable {Pub Sec A Ω : Type} {m k n : ℕ} (N : Source Pub Sec m)

/-- `θ = -(2 ⟨x, ν⟩ + ‖ν‖²)/(2 σ_x²)` -/
def theta (ν : RealPair) (x : Pair) : ℝ := -(2 * dot (real x) ν + dot ν ν) / (2 * N.variance)
/-- The tests perform Gaussian rejection for shifts of norm about `B σ_x` at most. This is `Moulin.Rejection.Test.Fair`
with the variance of the source. -/
structure Fair (T : Test A k) (B : ℝ) : Prop where
  shift_le : ∀ a, dot (T.ν a) (T.ν a) ≤ (1.0000005 * B) ^ 2 * N.variance
  p₀_nonneg : ∀ a j, 0 ≤ T.p₀ a j
  p₀_pos : ∀ a, 0 < ∑ j, T.p₀ a j
  p₀_le : ∀ a, ∑ j, T.p₀ a j ≤ 0.738
  room : ∀ a, (∑ j, T.p₀ a j) * Real.exp (9 * B) ≤ 0.989
  p_nonneg : ∀ a j x, 0 ≤ T.p a j x
  p_le : ∀ a x, ∑ j, T.p a j x ≤ 1
  shut : ∀ a j x, T.p₀ a j = 0 → T.p a j x = 0
  window : ∀ a j x, -(16.8 * B) ≤ theta N (T.ν a) x → theta N (T.ν a) x ≤ 9 * B →
    |T.p a j x - T.p₀ a j * Real.exp (theta N (T.ν a) x)| ≤ T.p₀ a j * Real.exp (theta N (T.ν a) x) / 2 ^ 41
  above_le : ∀ a j x, 9 * B < theta N (T.ν a) x → theta N (T.ν a) x ≤ 16.8 * B →
    T.p a j x ≤ T.p₀ a j * Real.exp (theta N (T.ν a) x) * (1 + 1 / 2 ^ 41)
  above_ge : ∀ a x, 9 * B < theta N (T.ν a) x → theta N (T.ν a) x ≤ 16.8 * B →
    (∑ j, T.p₀ a j) * Real.exp (theta N (T.ν a) x) - 0.738 * (Real.exp (theta N (T.ν a) x) - Real.exp (9 * B)) -
      (∑ j, T.p₀ a j) * Real.exp (9 * B) / 2 ^ 41 ≤ ∑ j, T.p a j x
/-- No coordinate of a shift is larger than `D`. With `D = ∞` this asks nothing. -/
def Flat (T : Test A k) (D : ℝ≥0∞) : Prop :=
  ∀ a, (∀ i, ENNReal.ofReal |(T.ν a).1 i| ≤ D) ∧ ∀ i, ENNReal.ofReal |(T.ν a).2 i| ≤ D

/-! ## The game -/
/-- The normal part `ε` of the dither. -/
def noise : Measure RealPair := (normal 5 √(N.variance / N.split)).prod (normal 6 √(N.variance / N.split))
/-- One attempt on the nonce `x`: outcome `j + 1` comes with probability `p` and shows `x + ν + ε`. -/
def attempt (T : Test A k) (a : A) (x : Pair) : Measure (Shown k) :=
  ∑ j, ENNReal.ofReal (T.p a j x) • (noise N).map (fun ε => (j.succ, real x + T.ν a + ε)) +
    ENNReal.ofReal (1 - ∑ j, T.p a j x) • Measure.dirac (0, 0)
/-- A move names one of `n` blocks, one of its `m` attempts and an action, or it is idle. -/
abbrev Move (n m : ℕ) (A : Type) := Option (Fin n × Fin m × A)
/-- What the environment knows: its coins, the public parts of all blocks, and what the first `t` steps showed. -/
abbrev View (Ω Pub : Type) (n k t : ℕ) := History (Ω × (Fin n → Pub)) k t
/-- The attempts that the strategy `σ` has used along a history. -/
def used (σ : ∀ t, View Ω Pub n k t → Move n m A) : ∀ t, View Ω Pub n k t → Finset (Fin n × Fin m)
  | 0, _ => ∅
  | t + 1, h => match σ t h.past with
    | none => used σ t h.past
    | some v => insert (v.1, v.2.1) (used σ t h.past)
variable [MeasurableSpace Ω] [MeasurableSpace Pub]
/-- An environment over `n` blocks: coins and a measurable strategy that uses each attempt once at most. -/
structure Environment (Ω Pub A : Type) [MeasurableSpace Ω] [MeasurableSpace Pub] (n m k : ℕ) where
  coins : Measure Ω
  prob : IsProbabilityMeasure coins
  σ : ∀ t, View Ω Pub n k t → Move n m A
  measurable : ∀ t v, MeasurableSet {h | σ t h = v}
  once : ∀ t h i j a, σ t h = some (i, j, a) → (i, j) ∉ used σ t h
variable (T : Fin n → Test A k) (Z : Environment Ω Pub A n m k)
/-- The distribution of the view after `t` steps, for fixed public parts `α` and secret parts `β` of the blocks. Block `i`
runs the tests `T i`. -/
def history (α : Fin n → Pub) (β : Fin n → Sec) : ∀ t, Measure (View Ω Pub n k t)
  | 0 => Z.coins.map fun ω => ((ω, α), Fin.elim0)
  | t + 1 => (history α β t).bind fun h =>
      ((Z.σ t h).elim (Measure.dirac (0, 0)) fun v => attempt N (T v.1) v.2.2 (N.nonce (α v.1) (β v.1) v.2.1)).map
        fun o => (h.1, Fin.snoc h.2 o)
variable [Fintype Pub] [Fintype Sec]
/-- The probability of an event `S` on views of `t` steps, over uniform blocks. -/
def chance (t : ℕ) (S : Set (View Ω Pub n k t)) : ℝ≥0∞ :=
  (∑ α, ∑ β, history N T Z α β t S) / (Fintype.card (Fin n → Pub) * Fintype.card (Fin n → Sec))

/-- A bound on the real chance of every event, in terms of its simulated chance, for `n` blocks and environments with at
most `Q` uses in any number of steps. Each block has tests of its own, which are fair at a bound `B ≤ B₀` of its own, and
whose shifts have no coordinate larger than `D`. An attempt may have any number of accepting outcomes. -/
def Bounded (B₀ : ℝ) (D : ℝ≥0∞) (bound : (n Q : ℕ) → ℝ≥0∞ → ℝ≥0∞) (cap : (n Q : ℕ) → Prop) : Prop :=
  ∀ k ≥ 1, ∀ (A Ω : Type) [Countable A] [MeasurableSpace Ω] (n : ℕ) (T : Fin n → Test A k) (B : Fin n → ℝ),
  (∀ i, 0 < B i ∧ B i ≤ B₀ ∧ Fair N (T i) (B i) ∧ Flat (T i) D) →
  ∀ (Z : Environment Ω Pub A n m k) (t Q : ℕ), cap n Q → (∀ h, #(used Z.σ t h) ≤ Q) →
  ∀ S, MeasurableSet S → chance N T Z t S ≤ bound n Q (chance N (fun i => (T i).ideal) Z t S)
/-- The bound of Rényi order `a`. Each block costs a factor `1 + s` under the root and adds `e`, and each use costs a
factor `1 + u` under the root. -/
def General (B₀ : ℝ) (D : ℝ≥0∞) (a : ℝ) (s u e : ℝ≥0∞) : Prop :=
  Bounded N B₀ D (fun n Q ε => ((1 + s) ^ n * (1 + u) ^ Q) ^ (1 / a) * ε ^ ((a - 1) / a) + n * e) fun _ _ => True
/-- The bound in numbers, when the blocks hold at most `c` attempts in all, used or not. -/
def Numbers (B₀ : ℝ) (D : ℝ≥0∞) (c : ℕ) (a : ℝ) (C e : ℝ≥0∞) : Prop :=
  Bounded N B₀ D (fun _ _ ε => C * ε ^ ((a - 1) / a) + e) fun n _ => n * m ≤ c
/-- Both forms at one order. The numbers follow from the general form. -/
def Row (B₀ : ℝ) (D : ℝ≥0∞) (a : ℝ) (s u e : ℝ≥0∞) (c : ℕ) (C E : ℝ≥0∞) : Prop :=
  General N B₀ D a s u e ∧ Numbers N B₀ D c a C E
/-- `σ_x²` is the variance of each coordinate of the nonce, whose mean is 0, for each value of the public part. -/
def Moments : Prop := ∀ α j i,
  let x (β : Sec) : ℝ := Sum.elim (real (N.nonce α β j)).1 (real (N.nonce α β j)).2 i
  ∑ β, x β = 0 ∧ ∑ β, x β ^ 2 = N.variance * Fintype.card Sec

/-! ## The claims -/
open Lines
/-- The profile with 18 directions. The variance of `ε` is a little below that of Moulin's game. -/
def source18 : Source p18.Public p18.Secret 238 := ⟨Profile.nonce, 477308375200, 165⟩
/-- The profile with 35 directions. The variance of `ε` is about six times that of Moulin's game. -/
def source35 : Source p35.Public p35.Secret 240 := ⟨Profile.nonce, 435109509120, 24⟩
/-- **The rejection theorem at the profile with 18 directions.** The bound 0.0546 lies 5% above that of the keys and
challenges that pass Moulin's tests in the row for up to 40 signers. There each coordinate of the shift `2 g c s` is at most
`2 · 20 · 49 · 4 = 7840`, and 7,841 leaves room for the scale `1/(1 - 1/P)`. The first two lines use this bound on the
coordinates, and the next two do not. The last two lines cover the row for up to 128 signers. Each order is the best one
found for its count of attempts. -/
def Claim18 : Prop :=
  Row source18 0.0546 7841 1680 (197 / 2 ^ 54) (395 / 2 ^ 65) (59 / 2 ^ 188) (2 ^ 60) (1040 / 1000) (1 / 2 ^ 130) ∧
  Row source18 0.0546 7841 672 (45 / 2 ^ 55) (275 / 2 ^ 67) (29 / 2 ^ 192) (2 ^ 64) (1216 / 1000) (1 / 2 ^ 131) ∧
  Row source18 0.0546 ∞ 1120 (47 / 2 ^ 51) (325 / 2 ^ 65) (119 / 2 ^ 191) (2 ^ 60) (1105 / 1000) (1 / 2 ^ 132) ∧
  Row source18 0.0546 ∞ 336 (7 / 2 ^ 52) (457 / 2 ^ 69) (59 / 2 ^ 194) (2 ^ 64) (1494 / 1000) (1 / 2 ^ 132) ∧
  Row source18 0.0627 9409 1424 (305 / 2 ^ 54) (459 / 2 ^ 65) (119 / 2 ^ 187) (2 ^ 60) (1071 / 1000) (1 / 2 ^ 128) ∧
  Row source18 0.0627 9409 480 (217 / 2 ^ 57) (185 / 2 ^ 67) (57 / 2 ^ 192) (2 ^ 64) (1339 / 1000) (1 / 2 ^ 130)
/-- **The rejection theorem at the profile with 35 directions**, for the row for up to 40 signers. -/
def Claim35 : Prop :=
  Row source35 0.0573 7841 464 (391 / 2 ^ 57) (111 / 2 ^ 65) (29 / 2 ^ 185) (2 ^ 60) (1037 / 1000) (1 / 2 ^ 128) ∧
  Row source35 0.0573 7841 256 (407 / 2 ^ 59) (375 / 2 ^ 68) (57 / 2 ^ 190) (2 ^ 64) (1355 / 1000) (1 / 2 ^ 128) ∧
  Row source35 0.0573 ∞ 464 (191 / 2 ^ 53) (295 / 2 ^ 66) (29 / 2 ^ 185) (2 ^ 60) (1258 / 1000) (1 / 2 ^ 128) ∧
  Row source35 0.0573 ∞ 144 (63 / 2 ^ 55) (415 / 2 ^ 69) (29 / 2 ^ 191) (2 ^ 64) (2785 / 1000) (1 / 2 ^ 130)
end MoulinTracked.Rejection
