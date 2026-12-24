import Common.Hardness
import Moulin.Statement.Nonce
/-! # The rejection theorem

An accepted attempt shows the shifted nonce `x + ν`, where the shift `ν` depends on the key. The theorem says that this
view is close, in Rényi divergence, to a view with no shift in which each attempt passes with a public probability. No key
appears: an environment names the shift and the test of each attempt, and may adapt them to all that it has seen.

An attempt has `k` accepting outcomes `1, .., k` and one rejecting outcome `0`. With `k = 1` the outcome is the accept bit
`b`. Forms of the protocol with fewer rounds also show which of several intervals accepted.

Ideal here: the signs and bits of the nonce are uniform, and the part `ε` of the dither that the proof uses is an exact
normal vector of variance `σ_x²/160`. The environment does not see the nonce when it names a shift. It is a classical
strategy of unbounded power with coins of its own, so it may hold the whole table of a random oracle.

Outside this theorem: the protocol opens the commitment `w` before the challenge, also on attempts that are then
rejected, and it shows the response modulo `q` after rounding. The ideal signer's proof pays for both. A smoothing bound
(`Dither.Split`) shows that, for all but a small fraction of matrices `A`, the rest of the dither makes `w` nearly uniform given
`x + ε`. So `w` and `c` become coins of the environment, and the response a randomized function of `x + ν + ε` and `w`. -/
noncomputable section
namespace Moulin.Rejection
open Common Finset MeasureTheory
open scoped ENNReal

abbrev RealPair := Vec 5 ℝ × Vec 6 ℝ
def real (x : Pair) : RealPair := (fun i => x.1 i, fun i => x.2 i)
def dot (x y : RealPair) : ℝ := ∑ i, x.1 i * y.1 i + ∑ i, x.2 i * y.2 i
/-- `θ = -(2 ⟨x, ν⟩ + ‖ν‖²)/(2 σ_x²)`, the logarithm of the ratio of the normal density at `x + ν` and at `x`. -/
def theta (ν : RealPair) (x : Pair) : ℝ := -(2 * dot (real x) ν + dot ν ν) / (2 * variance)

/-- A family of tests, named by the actions `a : A`. Each has a shift `ν`, and for each accepting outcome a public
probability `p₀` and the true probability `p`, which depends on the nonce. -/
structure Test (A : Type) (k : ℕ) where
  ν : A → RealPair
  p₀ : A → Fin k → ℝ
  p : A → Fin k → Pair → ℝ
variable {A Ω : Type} {k n : ℕ}

/-- The tests perform Gaussian rejection for shifts of norm about `B σ_x` at most. While `θ` lies in `[-16.8 B, 9 B]`,
each outcome has probability `p₀ exp θ` up to a relative error of `2^-41`. Up to `16.8 B` it may fall short of that, by
a bounded amount in total. The factor `1.0000005` leaves room for the scale `1/(1 - 1/P)` of the real shift. For larger `|θ|` it is asked only that the chances
sum to at most 1 and that an outcome with `p₀ = 0` never comes. -/
structure Test.Fair (T : Test A k) (B : ℝ) : Prop where
  shift_le : ∀ a, dot (T.ν a) (T.ν a) ≤ (1.0000005 * B) ^ 2 * variance
  p₀_nonneg : ∀ a j, 0 ≤ T.p₀ a j
  p₀_pos : ∀ a, 0 < ∑ j, T.p₀ a j
  p₀_le : ∀ a, ∑ j, T.p₀ a j ≤ 0.738
  room : ∀ a, (∑ j, T.p₀ a j) * Real.exp (9 * B) ≤ 0.989
  p_nonneg : ∀ a j x, 0 ≤ T.p a j x
  p_le : ∀ a x, ∑ j, T.p a j x ≤ 1
  shut : ∀ a j x, T.p₀ a j = 0 → T.p a j x = 0
  window : ∀ a j x, -(16.8 * B) ≤ theta (T.ν a) x → theta (T.ν a) x ≤ 9 * B →
    |T.p a j x - T.p₀ a j * Real.exp (theta (T.ν a) x)| ≤ T.p₀ a j * Real.exp (theta (T.ν a) x) / 2 ^ 41
  above_le : ∀ a j x, 9 * B < theta (T.ν a) x → theta (T.ν a) x ≤ 16.8 * B →
    T.p a j x ≤ T.p₀ a j * Real.exp (theta (T.ν a) x) * (1 + 1 / 2 ^ 41)
  above_ge : ∀ a x, 9 * B < theta (T.ν a) x → theta (T.ν a) x ≤ 16.8 * B →
    (∑ j, T.p₀ a j) * Real.exp (theta (T.ν a) x) - 0.738 * (Real.exp (theta (T.ν a) x) - Real.exp (9 * B)) -
      (∑ j, T.p₀ a j) * Real.exp (9 * B) / 2 ^ 41 ≤ ∑ j, T.p a j x
/-- The simulated tests have no shift, and each outcome has its public probability. -/
def Test.ideal (T : Test A k) : Test A k := ⟨fun _ => 0, T.p₀, fun a j _ => T.p₀ a j⟩

/-! ## The game -/
/-- What one step shows: the outcome, and a real vector, which is 0 unless the attempt passed. -/
abbrev Shown (k : ℕ) := Fin (k + 1) × RealPair
/-- The normal part `ε` of the dither. -/
def noise : Measure RealPair := (normal 5 √(variance / 160)).prod (normal 6 √(variance / 160))
/-- One attempt on the nonce `x`: outcome `j + 1` comes with probability `p` and shows `x + ν + ε`. -/
def Test.attempt (T : Test A k) (a : A) (x : Pair) : Measure (Shown k) :=
  ∑ j, ENNReal.ofReal (T.p a j x) • noise.map (fun ε => (j.succ, real x + T.ν a + ε)) +
    ENNReal.ofReal (1 - ∑ j, T.p a j x) • Measure.dirac (0, 0)
/-- A move names a block, one of its four attempts and an action, or it is idle. -/
abbrev Move (n : ℕ) (A : Type) := Option (Fin n × Fin 4 × A)
/-- The environment's coins, and what the first `t` steps showed. -/
abbrev History (Ω : Type) (k t : ℕ) := Ω × (Fin t → Shown k)
def History.past {t : ℕ} (h : History Ω k (t + 1)) : History Ω k t := (h.1, Fin.init h.2)
/-- The attempts that the strategy `σ` has used along a history. -/
def used (σ : ∀ t, History Ω k t → Move n A) : ∀ t, History Ω k t → Finset (Fin n × Fin 4)
  | 0, _ => ∅
  | t + 1, h => match σ t h.past with
    | none => used σ t h.past
    | some m => insert (m.1, m.2.1) (used σ t h.past)
variable [MeasurableSpace Ω]
/-- An environment over `n` blocks: coins and a measurable strategy that uses each attempt once at most. -/
structure Environment (Ω A : Type) [MeasurableSpace Ω] (k n : ℕ) where
  coins : Measure Ω
  prob : IsProbabilityMeasure coins
  σ : ∀ t, History Ω k t → Move n A
  measurable : ∀ t m, MeasurableSet {h | σ t h = m}
  once : ∀ t h i j a, σ t h = some (i, j, a) → (i, j) ∉ used σ t h
/-- The distribution of the history after `t` steps, for fixed blocks `β`. Block `i` runs the tests `T i`. -/
def history (T : Fin n → Test A k) (Z : Environment Ω A k n) (β : Fin n → Block) : ∀ t, Measure (History Ω k t)
  | 0 => Z.coins.map fun ω => (ω, Fin.elim0)
  | t + 1 => (history T Z β t).bind fun h =>
      ((Z.σ t h).elim (Measure.dirac (0, 0)) fun m => (T m.1).attempt m.2.2 ((β m.1).nonce m.2.1)).map fun o =>
        (h.1, Fin.snoc h.2 o)
/-- The probability of an event `S` on histories of `t` steps, over uniform blocks. -/
def chance (T : Fin n → Test A k) (Z : Environment Ω A k n) (t : ℕ) (S : Set (History Ω k t)) : ℝ≥0∞ :=
  (∑ β : Fin n → Block, history T Z β t S) / Fintype.card (Fin n → Block)

/-! ## The claims -/
/-- A bound on the real chance of every event, in terms of its simulated chance, for environments with at most `Q`
uses in any number of steps. Each block has tests of its own, which are fair at a bound `B ≤ 0.06273` of its own. -/
def Bounded (k : ℕ) (bound : (n Q : ℕ) → ℝ≥0∞ → ℝ≥0∞) (cap : ℕ → Prop) : Prop :=
  ∀ (A Ω : Type) [Countable A] [MeasurableSpace Ω] (n : ℕ) (T : Fin n → Test A k) (B : Fin n → ℝ),
  (∀ i, 0 < B i ∧ B i ≤ 0.06273 ∧ (T i).Fair (B i)) →
  ∀ (Z : Environment Ω A k n) (t Q : ℕ), cap Q → (∀ h, #(used Z.σ t h) ≤ Q) →
  ∀ S, MeasurableSet S → chance T Z t S ≤ bound n Q (chance (fun i => (T i).ideal) Z t S)
/-- The bound of Rényi order 512. Each of `min n Q` blocks costs a factor just under `1 + 2^-63` below the root and adds
just under `2^-199`, and each use costs a factor just under `1 + 2^-60` below the root. -/
def General (k : ℕ) : Prop := Bounded k (fun n Q ε =>
  ((1 + 57693 / 2 ^ 79) ^ min n Q * (1 + 120635 / 2 ^ 77) ^ Q) ^ (1 / 512 : ℝ) * ε ^ (511 / 512 : ℝ) +
    (min n Q : ℕ) * (44477 / 2 ^ 215)) fun _ => True
/-- The same bound in numbers, for up to `2^60` and up to `2^64` uses. The added term is then `2^-139` or `2^-135`. -/
def Numbers (k : ℕ) : Prop :=
  Bounded k (fun _ _ ε => 10021 / 10000 * ε ^ (511 / 512 : ℝ) + 1 / 2 ^ 139) (· ≤ 2 ^ 60) ∧
  Bounded k (fun _ _ ε => 1034 / 1000 * ε ^ (511 / 512 : ℝ) + 1 / 2 ^ 135) (· ≤ 2 ^ 64)
/-- **The rejection theorem**, for any number of accepting outcomes. -/
def Claim : Prop := ∀ k ≥ 1, General k ∧ Numbers k
/-- `σ_x²` is the variance of each coordinate of the nonce, whose mean is 0. -/
def Moments : Prop := ∀ g, ∑ β : Block, β.mixed g = 0 ∧ ∑ β : Block, β.mixed g ^ 2 = variance * Fintype.card Block
end Moulin.Rejection
