import ExactSeeds.Statement.Completes
import ExactSeeds.Statement.Further
/-! # The standard's loop with fewer gates than passes

A run may name fewer gates than attempts. An attempt with a mark takes no gate, and each other attempt takes the next one. This file
gives the result of such a run on fresh nonces, with no gate and no party in it, and of several such runs in turn. `Statement.Values` defines
marks and gates. -/
noncomputable section
namespace ExactSeeds.Completes
open Classical Finset Common
open LowerBounds.Exact (law fixedHash)

/-- At most `m` attempts on fresh nonces, with `g` gates. An attempt in which no part has a mark takes a gate and is a pass of the standard.
The loop ends at the first signature, or when no attempt or no gate is left. -/
def gated {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (σ : Slots) (A : Mat) (s : Pair) (mu : Bytes) :
    ℕ → ℕ → Prog Q R (Option Sig)
  | m + 1, g + 1 => do
    let y ← sample (nonce 5)
    let w := A.app (modq y)
    let (_, c) ← challengeOf hash mu (tops w)
    if σ.low.Clear (leakW w (scale c s.2)) ∧ σ.ClearY (leakY y (scale c s.1)) then
      (← pass hash A s mu y).elim (gated hash σ A s mu m g) fun x => pure (some x)
    else gated hash σ A s mu m (g + 1)
  | _, _ => pure none
/-- A lower bound on the chance that one attempt signs: the chance of a stock pass, less the terms for overflows and for the matrix. -/
def onePass (H : Bytes → Out) (σ : Slots) (B : ℕ) (A : Mat) (s : Pair) (mu : Bytes) : ℝ :=
  Further.chance H A s mu - (0.195356 * σ.delta + wide B A)

/-- **With a gate for each attempt** this is the standard's loop with `m` passes, in which a pass also fails if a part overflows its slots. -/
def GatedLoop : Prop := ∀ (H : Bytes → Out) (σ : Slots) (A : Mat) (s : Pair) (mu : Bytes) (m g : ℕ), size s.1 ≤ 4 → size s.2 ≤ 4 →
  m ≤ g → law (gated (fixedHash H) σ A s mu m g) = law (firstSome (cappedPass (fixedHash H) σ A s mu) m)
/-- **Loops in turn.** With a gate for each attempt, the first signature among `t` loops is that of the standard's loop with `t m` passes. -/
def TurnsLoop : Prop := ∀ (H : Bytes → Out) (σ : Slots) (A : Mat) (s : Pair) (mu : Bytes) (m g t : ℕ), size s.1 ≤ 4 → size s.2 ≤ 4 →
  m ≤ g → law (firstSome (gated (fixedHash H) σ A s mu m g) t) = law (firstSome (cappedPass (fixedHash H) σ A s mu) (t * m))
/-- The chance that the loop ends with no signature, if each attempt takes a gate with chance `a` and signs with chance `p`. -/
def fails (p a : ℝ) : ℕ → ℕ → ℝ
  | m + 1, g + 1 => (a - p) * fails p a m g + (1 - a) * fails p a m (g + 1)
  | _, _ => 1
/-- **The rate.** An attempt signs with chance at least `onePass`, and takes a gate with chance at most `0.195356 + ε_w`. So `t` loops in turn all
fail with chance at most `fails p a m g ^ t`, for each `p` and `a` within these bounds. At `a = 1` one loop has the bound `(1 - p)^min(m, g)`. -/
def GatedRate : Prop := ∀ (H : Bytes → Out) (σ : Slots) (B : ℕ) (A : Mat) (s : Pair) (mu : Bytes) (m g t : ℕ) (p a : ℝ),
  size s.1 ≤ 4 → size s.2 ≤ 4 → 0 ≤ p → p ≤ onePass H σ B A s mu → 0.195356 + wide B A ≤ a → a ≤ 1 →
  1 - fails p a m g ^ t ≤ ((law (firstSome (gated (fixedHash H) σ A s mu m g) t)).toOuterMeasure {o | o ≠ none}).toReal
/-- The rate of `t` runs on `m` attempts and `g` gates each, at a matrix that meets the premise on its terms, less `2⁻⁶⁰` for all losses. -/
def rate (p : ℝ) (m g t : ℕ) : ℝ := 1 - fails p 0.196 m g ^ t - 1 / 2 ^ 60
/-- **The rates in numbers,** for keys with `s₁ = 0` (`p = 0.176`) and for keys with calm challenges (`p = 0.132`). Each run takes
new gates, so 32 runs of one attempt need 32 gates. The last line shows the bound for runs of one attempt on ten gates, as in the code's first
batch of 32 attempts, and on two. -/
def Rates : Prop :=
  (0.175 < rate 0.176 1 1 1 ∧ 0.78 < rate 0.176 8 2 1 ∧ 0.94 < rate 0.176 16 2 1 ∧ 0.95 < rate 0.176 16 16 1 ∧
    0.62 < rate 0.176 1 1 5 ∧ 0.997 < rate 0.176 1 1 32 ∧ 0.997 < rate 0.176 8 2 4) ∧
  (0.131 < rate 0.132 1 1 1 ∧ 0.66 < rate 0.132 8 2 1 ∧ 0.83 < rate 0.132 16 2 1 ∧ 0.89 < rate 0.132 16 16 1 ∧
    0.5 < rate 0.132 1 1 5 ∧ 0.989 < rate 0.132 1 1 32 ∧ 0.986 < rate 0.132 8 2 4) ∧
  rate 0.176 1 1 10 < 0.86 ∧ rate 0.132 1 1 10 < 0.76 ∧ rate 0.176 1 1 2 < 0.33 ∧ rate 0.132 1 1 2 < 0.25
end ExactSeeds.Completes
