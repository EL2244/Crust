import Ml87.Glaze.Centred.Game.Statement.Heavy
import Ml87.Glaze.Groups.Statement.List
-- A copy of `Ml87.Glaze.Joined.Statement.Heavy` for keys on small groups.
/-! # The joined form: a program for the heavy draws

Lemma A12 (d) of proofs/glaze-joined.md, for one attempt. The draw for a block (`tilted` in `Statement/Terms`) calls it for the attempt that it picks. The program is that of
`Centred/Game/Statement/Heavy` on the widened scores: a loop of at most `r` rounds, each of which picks a part of the lack, draws each summand of the total with its distribution tilted by
`e^(s y)`, and accepts by a test on integers and a coin that undoes the tilt. If no round accepts, a plain draw serves. It reads the row, the challenge and the cheaters' entries, and no key.

What differs from that file. A tilted honest score comes from 257 normal values with a shifted mean and a smaller variance. A cheater's score is quadratic in its radius, and its bound takes the larger
end and a term for the curvature. The direction is a fraction, the matrix has 13 bits, and the comb has 128 points.

The limits of that file hold. The draws and masses are exact, and `Tolerates` allows each round a relative error of `2⁻¹¹`. The tilted cosine and the radius beyond the ends are named and have no
program. Time is not counted, and the number of heavy draws has no cap, where Lemma A12 (d) stops after 32. The claims take the figure `Z` of the lack as a premise. -/
noncomputable section
namespace Glaze.Game.Joined.Heavy
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest
open Finset hiding image
open scoped ENNReal RealInnerProductSpace
open Game.Heavy (keep weighted loop toward long extended Stays shape Resembles)

/-! ## One cheater, on the side `σ = ±1` and at the tilt `s` -/
section
variable (L : Line) (c : Chal) (σ : ℤ) (s : ℝ) (x : Entry)
/-- The largest value of `σ` times the score that the cheater can prove, in units. -/
def utmost (w : Twist .spec) : ℤ :=
  let scores := x.score L w c '' Set.Icc (lowEnd (x.shell w)) (highEnd (x.shell w))
  (if σ = 1 then sSup scores else -sInf scores) + L.slack
/-- `-σ k` for the cheater's own `k = (κ c, ς)`, and its direction `a/d`, on the real scale. -/
def padded : Vec 257 := WithLp.toLp 2 fun i => -σ * Fin.snoc (α := fun _ => ℤ) (polyMul (selfAdjoint x.κ) c) (x.room L c).sqrt i / L.scale
def dir : Vec 257 := WithLp.toLp 2 fun i => x.a i / (2 ^ 12 * x.d)
/-- A bound on that value in nats, from two shifts and the inner product `ξ` of `-σ k` with `O* a/d`. The margin holds the slack, the distance of `O°` from `O*` and all but rare roundings. -/
def boundAt (j : Shifts) (ξ : ℝ) : ℝ :=
  let n := shell (x.j + j.1) (x.j' + j.2); let l : ℝ := lowEnd n / 2 ^ 10; let h : ℝ := highEnd n / 2 ^ 10
  max (l * ξ - σ * L.t * l ^ 2 / 2) (h * ξ - σ * L.t * h ^ 2 / 2) + L.t * (h - l) ^ 2 / 8 + σ * L.Ct + L.slack * unit + 2 / 10 ^ 6 + L.B / 12
def bound (y : Shifts × ℝ) : ℝ := boundAt L σ x y.1 (‖padded L c σ x‖ * ‖dir x‖ * y.2)
/-- A twist with the weight `e^(s · utmost)`: tilted shifts and cosine, the words, the coins of the rounding, and a coin that passes from the bound to the value. -/
def turned : PMF (Option (Twist .spec)) :=
  mix ((shape.tilted fun y => s * bound L c σ x y).prod ((stdGaussian (Vec 257)).prod (Measure.pi long))) fun (y, g₀, g) => do
    let w : Twist .spec := (⟨extended (dir x) (‖dir x‖ • toward (padded L c σ x) y.2 g₀) g, ← Common.unif _⟩, y.1)
    if Stays w.1.word then keep (s * (bound L c σ x y - utmost L c σ x w * unit)) w else pure none
def turnedMass : ℝ≥0∞ := ∫⁻ y, .ofReal (exp (s * bound L c σ x y)) ∂shape
end

/-! ## The opened sum -/
variable (L : Line)
/-- An uncut score `n` with the weight `e^(s n)`: a normal latent with the mean `-s k/(1 + s t)` and the variance `1/(1 + s t)`, the dither, and a coin for the dither. -/
def leaning (s : ℝ) : PMF (Option ℤ) :=
  mix (Measure.pi fun i : Fin 257 => gaussianReal (if i = 0 then -s * L.B / (1 + s * L.t) else 0) (1 + s * L.t)⁻¹.toNNReal) fun g => do
    let θ := L.Ct - L.B * g 0 - L.t * (∑ i, g i ^ 2) / 2
    let n ← dithered θ; keep (|s| * 0.0012 - s * (n * unit - θ)) n
def leaningMass (s : ℝ) : ℝ≥0∞ := .ofReal (exp (s * L.Ct - 257 / 2 * log (1 + s * L.t) + s ^ 2 * L.B ^ 2 / (2 * (1 + s * L.t)) + |s| * 0.0012))
/-- The sum of `h` scores with a radius beyond the ends, first at the place `i`. -/
def outside (h : ℕ) : PMF (Option ℤ) := do
  let i ← interval 0 (h - 1)
  let n ← each h fun j => freeScore L (if (j : ℤ) = i then (chiLaw 257)[|(Set.Ico (endAt 0) (endAt 63))ᶜ] else chiLaw 257)
  pure (if ∀ j : Fin h, (j : ℤ) < i → ¬ (n j).2 then some (∑ j, (n j).1) else none)
/-- The point `K ln 2 + ε` in units, and its mass for `K` in `I` with the weight `e^(s E)`. -/
def point (y : ℤ × ℕ) : ℤ := y.1 * (3 * 2 ^ 37) + y.2
def pointMass (I : Set ℤ) (s : ℝ) (y : ℤ × ℕ) : ℝ≥0∞ := if y.1 ∈ I then 2 ^ (-(y.1 + 1)) * L.tooth y.2 * .ofReal (exp (s * (point y * unit))) else 0

/-! ## The loop -/
/-- The proposal for a part of the lack: the side, the tilt, the range of `K`, and the sum of the honest scores with its mass. -/
structure Proposal where (σ : ℤ) (s : ℝ) (I : Set ℤ) (scores : PMF (Option ℤ)) (scoresMass : ℝ≥0∞)
/-- The tilt, `Λ/((T' + 1) B²)` rounded down, and at most 82. -/
def tilt : ℕ := min 82 (10 ^ 7 * L.level / ((L.T' + 1) * L.bt ^ 2))
/-- `f₁`, `f₂` and `f₃`. -/
def proposal (h : ℕ) : Fin 3 → Proposal :=
  let added (s : ℝ) := (Game.Heavy.every fun _ : Fin h => leaning L s).map (Option.map (∑ i, · i))
  ![⟨1, tilt L, Set.Iio 0, added (tilt L), leaningMass L (tilt L) ^ h⟩, ⟨-1, tilt L, Set.Ici L.chain, added (-tilt L), leaningMass L (-tilt L) ^ h⟩,
    ⟨1, 0, Set.Ico 0 L.chain, outside L h, h * 2⁻¹ ^ 77⟩]
variable {ι : Type} [Fintype ι] (C : Finset ι) (e : ι → Option Entry) (c : Chal)
/-- The first or the last point of the window. -/
def Proposal.edge (P : Proposal) (L : Line) : ℤ := if P.σ = 1 then L.start else L.start + Row.window - 1
/-- The mass of a proposal, short of a factor that all parts share, which the chance of kept words gives. -/
def Proposal.mass (P : Proposal) : ℝ≥0∞ := (∑' y, pointMass L P.I (P.σ * P.s) y) * P.scoresMass *
  (∏ l ∈ C, (e l).elim 1 (turnedMass L c P.σ P.s)) * .ofReal (exp (-(P.σ * P.s * (P.edge L * unit))))
/-- The draws of a part, the test on integers, and the coin that undoes the tilt. -/
def Proposal.draw (P : Proposal) : OptionT PMF ((ι → Twist .spec) × ℤ) := do
  let y ← OptionT.lift (weighted (pointMass L P.I (P.σ * P.s)))
  let n ← OptionT.mk P.scores
  let ω ← OptionT.mk (Game.Heavy.every fun l => if l ∈ C then (e l).elim (pure none) (turned L c P.σ P.s) else some <$> twisting .spec)
  let v := point y + n
  let gap := P.σ * (v - P.edge L) + if P.σ = 1 then most L C e ω c else -least L C e ω c
  if Provable L C e ω c ∧ 0 ≤ gap then OptionT.mk (keep (P.s * (gap * unit)) (ω, v)) else OptionT.mk (pure none)
/-- A round picks a part by the masses. -/
def oneRound (h : ℕ) : PMF (Option ((ι → Twist .spec) × ℤ)) := do
  ((proposal L h (← weighted fun j => (proposal L h j).mass L C e c)).draw L C e c).run
/-- **The sampler**, with at most `r` rounds. -/
def sampler (r : ℕ) : Heavy ι .spec := fun C e c h => loop (oneRound L C e c h) (do pure (← tossed ι .spec, (← total L h).1)) r

/-! ## The claims -/
/-- **A round accepts** with at least `2⁶³` times the mass of the weights, and the values that it accepts have masses in proportion to the weights, but for a part of mass `2⁻²⁷³`. -/
def Accepts : Prop := ∀ L ∈ lines, ∀ (C : Finset (Party L.toRow)) h e c, L.Crew C h → Fit c →
  ∃ M ≤ (2⁻¹ ^ 63 : ℝ≥0∞), (∀ x, M * oneRound L C e c h (some x) ≤ weight L C e c h x) ∧
    ∑' x, weight (R := .spec) L C e c h x ≤ M * ∑' x, oneRound L C e c h (some x) + 2⁻¹ ^ 273
/-- **The sampler covers the weights**, at each figure `Z` of the lack with `Z - 1 ≥ 2⁻⁷⁴`. The first part of the remainder falls with the number of rounds. The second part pays for roundings and
dithers beyond the margins. -/
def Serves : Prop := ∀ L ∈ lines, ∀ Z tail fail r, Chances L .spec Z tail fail → 2⁻¹ ^ 74 ≤ Z - 1 →
  Covers L Z ((Z - 1) * (1 - 2⁻¹ ^ 11) ^ r + 2⁻¹ ^ 273) (sampler (ι := Party L.toRow) L r)
/-- **Rounds with errors still serve**, with any last draw, if the figure has room of one part in 512. -/
def Tolerates : Prop := ∀ L ∈ lines, ∀ Z Z₀ tail fail (once : _ → _ → _ → _ → _) (last : Heavy (Party L.toRow) .spec) r, Chances L .spec Z₀ tail fail → 2⁻¹ ^ 74 ≤ Z₀ - 1 →
  (1 + 2⁻¹ ^ 9) * (Z₀ - 1) ≤ Z - 1 → (∀ C h e c, L.Crew C h → Fit c → Resembles (once C e c h) (oneRound L C e c h)) →
  Covers L Z ((Z - 1) * (1 - 2⁻¹ ^ 12) ^ r + 2⁻¹ ^ 272) fun C e c h => loop (once C e c h) (last C e c h) r
/-- **The premise on heavy draws is met** in the setting of each list, from `2¹⁹` rounds on and at the remainder `2⁻²⁷²`. -/
def Specifies : Prop := ∀ ρ ∈ keys, ∀ l : Listing ρ, l.Checks → ∀ more r Z tail fail, 2 ^ 19 ≤ r → (∀ L ∈ lines, Chances L .spec Z tail fail) →
  2⁻¹ ^ 74 ≤ Z - 1 → Z - 1 ≤ 2⁻¹ ^ 71 → (l.setting more fun t => sampler (lineAt ρ t) r).Covered Z (2⁻¹ ^ 272)
/-- **Control.** With no round the plain draw is left, and it does not serve: on row 149 it leaves out a mass above `2⁻²⁰⁰`. -/
def PlainFails : Prop := ∀ L ∈ lines, L.number = 149 → ∀ Z ≤ 1 + 2⁻¹ ^ 71, ¬ Covers L Z (2⁻¹ ^ 200) (sampler (ι := Party L.toRow) L 0)

end Glaze.Game.Joined.Heavy
