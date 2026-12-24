import Ml87.Glaze.Centred.Game.Statement.Key
import Ml87.Glaze.JointTest.Statement.Held
import Ml87.Glaze.JointTest.Statement.Nonce
import Ml87.Glaze.Centred.JointTest.Statement.Steer
-- A copy of `Glaze.Centred.Game.Statement.Attempt` at the constants of ML-DSA-87.
/-! # Glaze: one attempt at one party, and the relation that it proves

Section 6 of specs/glaze.md, and Table 8 of proofs/glaze.md. Before the toss a party draws a direction and two indices. The toss
gives it a rotation and two shifts. It then draws a radius within the shell that the shifted indices name, and its nonce. Once the
challenge is known it draws its score.

**Ideal here.** The private draws are exact, in real arithmetic, as in the exact model of the proof. A secret real value is held as
its distribution (`JointTest/Statement/Held`). The rotation is any distribution on public words with two maps: an exact
rotation for the party, and an integer matrix for the relation. `Statement/Rotation` has the words and programs of the specification. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open MeasureTheory Finset Classical JointTest
variable {ρ : Row}

/-- How a toss gives a rotation. -/
structure Rotation where
  Word : Type
  law : PMF Word
  /-- `O`, which the party applies to its direction. -/
  exact : Word → (Vec 257 ≃ₗᵢ[ℝ] Vec 257)
  /-- `2⁴⁰ O°`, the matrix of the relation before its last rounding. -/
  computed : Word → Fin 257 → Fin 257 → ℤ
variable {R : Rotation}
/-- What the toss gives one party for one attempt: the word, the coins of the last rounding, and two shifts. -/
structure Twist (R : Rotation) where (word : R.Word) (coins : Fin 257 → Fin 257 → Fin (2 ^ 26)) (shift shift' : ZMod 32)
def Rotation.twist (R : Rotation) : PMF (Twist R) := do
  pure ⟨← R.law, ← Common.unif _, ← Common.unif _, ← Common.unif _⟩
/-- `Õ`, with 14 bits after the point. -/
def Twist.rounded (w : Twist R) (i j : Fin 257) : ℤ := (R.computed w.word i j + (w.coins i j).val) / 2 ^ 26

/-- The values that a party fixes before the toss. -/
structure Entry where (κ : Fin 128 → ℤ) (a : Fin 257 → ℤ) (j j' : ZMod 32)
/-- Each entry of the direction fits four balanced digits in base 9. -/
def Entry.Fits (e : Entry) : Prop := ∀ t, |e.a t| ≤ 3280
def Entry.shell (e : Entry) (w : Twist R) : ℕ := Game.shell (e.j + w.shift) (e.j' + w.shift')
/-- `b² - ‖κ c‖²`, whose root is the pad. -/
def Entry.room (ρ : Row) (e : Entry) (c : Chal) : ℤ := ρ.b ^ 2 - ∑ t, polyMul (selfAdjoint e.κ) c t ^ 2
/-- `n₁`, the integer nearest to `⟨(κ c, ς), Õ a⟩ / 9⁶`. -/
def Entry.top (ρ : Row) (e : Entry) (w : Twist R) (c : Chal) : ℤ :=
  let k : Fin 257 → ℤ := Fin.snoc (α := fun _ => ℤ) (polyMul (selfAdjoint e.κ) c) (e.room ρ c).sqrt
  (∑ i, k i * ∑ t, w.rounded i t * e.a t + 265720) / 9 ^ 6
/-- The part of the relation that reads neither radius nor score. -/
def Entry.InRange (ρ : Row) (e : Entry) (w : Twist R) (c : Chal) : Prop :=
  e.Fits ∧ Short e.κ ∧ ∑ t, e.a t ^ 2 ≤ 4101 ^ 2 ∧ 0 ≤ e.room ρ c ∧ |e.top ρ w c| ≤ 21523360
/-- **The relation**, for the radius `r` on the scale `2¹⁰` and the score `x`, which is the sent value less the share of the coin. -/
def Entry.Proves (ρ : Row) (e : Entry) (w : Twist R) (c : Chal) (r : ℤ) (x : Score) : Prop :=
  e.InRange ρ w c ∧ r - lowEnd (e.shell w) ∈ Set.Icc 0 6560 ∧ highEnd (e.shell w) - r ∈ Set.Icc 0 6560 ∧
  ∃ s : ℤ, |s| ≤ slack ∧ x + (ρ.half + ρ.m₀ * r * e.top ρ w c : ℤ) = s

/-! ## The draws of an honest party -/
/-- Before the toss: the rounded direction and two indices, beside the distribution of the unit vector. -/
def listed (κ : Fin 128 → ℤ) : PMF (Entry × Measure (Vec 257)) := do
  let a ← look (sphereLaw 257) fun u => pure fun t => round (2 ^ 12 * u t)
  pure (⟨κ, a.1, ← Common.unif _, ← Common.unif _⟩, a.2)
/-- At Commit: the rounded radius, the nonce, and the distribution of the latent `g = ϱ O â` given both. -/
def committed (ρ : Row) (A : Mat) (x : Pair) (p : Entry × Measure (Vec 257)) (w : Twist R) : PMF ((ℤ × Measure (Vec 257)) × Pair) := do
  let r ← look ((p.2.prod (within (p.1.shell w))).map fun y => (y.2, y.2 • R.exact w.word y.1)) fun y => pure (round (2 ^ 10 * y.1))
  let y ← look (r.2.map (·.2)) (nonceLaw (images A) ((ρ.checked x p.1.κ).party 0))
  pure ((r.1, y.2), parts y.1)
/-- A discrete Gaussian on the grid of scores, with centre `θ - r₁²/2` and variance `r₁² + u₀²/12`, for `r₁ = 2⁻¹⁴` nat. -/
def dithered (θ : ℝ) : PMF ℤ := gauss (√(2⁻¹ ^ 28 + unit ^ 2 / 12) / unit) ((θ - 2⁻¹ ^ 29) / unit)
/-- At Score: the padded score `-⟨k, g⟩ - B²/2` with its dither. -/
def scored (ρ : Row) (x : Pair) (κ : Fin 128 → ℤ) (g : Measure (Vec 257)) (c : Chal) : PMF ℤ :=
  mix g fun g => dithered (((ρ.checked x κ).party fun k => c k).padded g)

end Glaze.Game
