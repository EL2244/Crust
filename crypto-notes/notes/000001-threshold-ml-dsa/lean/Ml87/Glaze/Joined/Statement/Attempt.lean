import Ml87.Glaze.Centred.Game.Statement.Protocol
import Ml87.Glaze.Joined.Statement.Line
import Ml87.Glaze.Joined.Statement.Steer
-- A copy of `Glaze.Joined.Statement.Attempt` at the constants of ML-DSA-87.
/-! # The joined form: one attempt at one party, and the relation that it proves

Sections 2 and 3 of proofs/glaze-joined.md. The toss gives a party one rotation for each block, rounded at 13 bits, and two shifts for each attempt. The direction of a cheater is a fraction with a
denominator of at most six. The private draws of an honest party are exact, and a secret real value is held as its distribution, as in `Ml87/Glaze/Centred`. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open MeasureTheory Finset Classical JointTest
variable {R : Rotation}

/-- The rotation of a party for one block: the word and the coins of the last rounding. -/
structure Turn (R : Rotation) where (word : R.Word) (coins : Fin 257 → Fin 257 → Fin (2 ^ 27))
def turning (R : Rotation) : PMF (Turn R) := do pure ⟨← R.law, ← Common.unif _⟩
/-- `Õ`, with 13 bits after the point. -/
def Turn.rounded (w : Turn R) (i j : Fin 257) : ℤ := (R.computed w.word i j + (w.coins i j).val) / 2 ^ 27
abbrev Shifts := ZMod 32 × ZMod 32
/-- What one attempt reads of the toss. -/
abbrev Twist (R : Rotation) := Turn R × Shifts
def twisting (R : Rotation) : PMF (Twist R) := do pure (← turning R, ← Common.unif Shifts)
/-- What the toss gives one party for a block: one rotation, and shifts for each of its `K` attempts. -/
abbrev Spin (R : Rotation) := Turn R × (ℕ → Shifts)
def spinning (R : Rotation) (K : ℕ) : PMF (Spin R) := do pure (← turning R, padWith 0 (← Common.unif (Fin K → Shifts)))
def Spin.at (w : Spin R) (k : ℕ) : Twist R := (w.1, w.2 k)

/-- The values that a party fixes before the toss. The direction is `a/d`, and an honest party has `d = 1`. -/
structure Entry where (κ : Fin 128 → ℤ) (a : Fin 257 → ℤ) (d : ℕ) (j j' : ZMod 32)
def Entry.shell (e : Entry) (w : Twist R) : ℕ := Game.shell (e.j + w.2.1) (e.j' + w.2.2)
/-- `b² - ‖κ c‖²`, whose root is the pad. -/
def Entry.room (L : Line) (e : Entry) (c : Chal) : ℤ := L.b ^ 2 - ∑ t, polyMul (selfAdjoint e.κ) c t ^ 2
/-- `n₁`, the integer nearest to `⟨(κ c, ς), Õ a/d⟩ / 2²⁰`. -/
def Entry.top (L : Line) (e : Entry) (w : Twist R) (c : Chal) : ℤ :=
  let k : Fin 257 → ℤ := Fin.snoc (α := fun _ => ℤ) (polyMul (selfAdjoint e.κ) c) (e.room L c).sqrt
  (∑ i, k i * ∑ t, w.1.rounded i t * e.a t + 2 ^ 19 * e.d) / (2 ^ 20 * e.d)
/-- The part of the relation that reads neither radius nor score. -/
def Entry.InRange (L : Line) (e : Entry) (w : Twist R) (c : Chal) : Prop :=
  Short e.κ ∧ e.d ∈ Set.Icc 1 6 ∧ ∑ t, e.a t ^ 2 ∈ Set.Ioc (e.d ^ 2 * (4101 ^ 2 - 2 ^ 17) : ℤ) (e.d ^ 2 * 4101 ^ 2) ∧ 0 ≤ e.room L c ∧ |e.top L w c| ≤ L.N₁
/-- The score at the radius `r` on the scale `2¹⁰`, short of the slack. -/
def Entry.score (L : Line) (e : Entry) (w : Twist R) (c : Chal) (r : ℤ) : ℤ := L.C - L.m₀ * r * e.top L w c - L.m₁ * r ^ 2
/-- **The relation**, for the radius `r` and the score `x`, which is the sent value less the share of the coin. -/
def Entry.Proves (L : Line) (e : Entry) (w : Twist R) (c : Chal) (r : ℤ) (x : Score) : Prop :=
  e.InRange L w c ∧ r - lowEnd (e.shell w) ∈ Set.Ico 0 (2 ^ 13) ∧ highEnd (e.shell w) - r ∈ Set.Ico 0 (2 ^ 13) ∧
  ∃ s : ℤ, |s| ≤ L.slack ∧ x = (e.score L w c r + s : ℤ)

/-! ## The draws of an honest party -/
/-- Before the toss: the rounded direction and two indices, beside the distribution of the unit vector. No entry is refused. -/
def listed (κ : Fin 128 → ℤ) : PMF (Entry × Measure (Vec 257)) := do
  let a ← look (sphereLaw 257) fun u => pure fun t => round (2 ^ 12 * u t)
  pure (⟨κ, a.1, 1, ← Common.unif _, ← Common.unif _⟩, a.2)
/-- The rounded radius, and the distribution of the latent `g = ϱ O â` given it. -/
def radius (p : Entry × Measure (Vec 257)) (w : Twist R) : PMF (ℤ × Measure (Vec 257)) :=
  (look ((p.2.prod (within (p.1.shell w))).map fun y => (y.2, y.2 • R.exact w.1.word y.1)) fun y => pure (round (2 ^ 10 * y.1))).map fun r => (r.1, r.2.map (·.2))
/-- At Commit: the rounded radius, the nonce with the centre `(1 + t) X κ⁻¹ g₀`, and the distribution of the latent given both. -/
def committed (L : Line) (A : Mat) (x : Pair) (p : Entry × Measure (Vec 257)) (w : Twist R) : PMF ((ℤ × Measure (Vec 257)) × Pair) := do
  let r ← radius p w
  let y ← look r.2 fun g => nonceLaw (images A) ((L.checked x p.1.κ).party 0) (√(1 + L.t) • g)
  pure ((r.1, y.2), parts y.1)
/-- The widened score `-⟨k, g⟩ - t ‖g‖²/2 + C_t`. -/
def Line.widened (L : Line) (x : Pair) (κ : Fin 128 → ℤ) (c : Chal) (g : Vec 257) : ℝ :=
  ((L.checked x κ).party fun k => c k).padded (√(1 + L.t) • g) - L.t * ‖g‖ ^ 2 / 2 + 257 / 2 * Real.log (1 + L.t)
/-- At Score: this score with its dither. -/
def scored (L : Line) (x : Pair) (κ : Fin 128 → ℤ) (g : Measure (Vec 257)) (c : Chal) : PMF ℤ := mix g fun g => dithered (L.widened x κ c g)

end Glaze.Game.Joined
