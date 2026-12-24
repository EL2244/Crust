import Glaze.Centred.Game.Statement.Whole
-- A copy of `Glaze.Game.Statement.Heavy` for lists of rows, files and three widths.
/-! # Glaze: a program for the heavy draws

The second half of lemma 9 (d) of the proof. A heavy draw gives a toss and an opened sum `v` with masses in proportion to the chance of the toss
times the lack. The program is a loop of at most `r` rounds. A round picks one of the three parts of the lack and draws each summand of the
total on its own, with its distribution tilted by `e^(t y)` at the value `y`. It accepts if the total lies on the right side of the window's edge, and
then with the chance `e^(-t gap)`, which undoes the tilt. If no round accepts, a plain draw serves. The program reads the row, the challenge and
the cheaters' entries, and no key.

The draws. Uniform values, coins, normal values, the dither of a score, a radius or a norm from the chi distribution on a given range, a
geometric `K` with one of 128 points of the comb, and for each cheater two shifts with a cosine. The last one has 126 pieces by shell and sign, each
with the log-concave density `(1 - u²)¹²⁷ e^(γ u)` and a mass that is an integral on the line. It and the radius beyond the ends need inversion or
a like method, since a plain draw with a coin would rarely pass. These draws are named here and have no program. The source has programs for its own rows (`Glaze/Game/Statement/Line`), which are not copied.

Precision and time. The draws and masses are exact. `Tolerates` allows each round a relative error of `2⁻¹¹` in its masses, where proofs/glaze.md allows
`2⁻²⁴`, and an absolute one of `2⁻²¹²` in all. It then takes twice the rounds, and it does not say which programs meet it. Time is not counted. A round
makes at most `N` tosses. The number of heavy draws has the mean `0.274` or less at `Qa = 2⁷²` and no cap here, where that file stops after 32 and pays
`2⁻¹⁷²`, so the worst run makes `Qa` draws of `r` rounds. If a cheater has no entry, or one out of range, all rounds fail.

Other departures from proofs/glaze.md. The proof there draws from convolutions and leaves out parts of small mass. Here the tilt makes each proposal a product,
and no part is left out. That proof bounds the chance that a round accepts by `2⁻¹²`. Here it is at least `2⁻¹¹` times the mass of the weights over `Z - 1`,
which is all that the cover needs. The weights here also hold the words at which lemma R makes an exception, and the margin of a proposal is wide
enough for all kept words. A round fails at words that the stream does not keep, where that proof makes a plain draw. -/
noncomputable section
namespace Glaze.Game.Heavy
open Common hiding Vec
open Common.Threshold MeasureTheory ProbabilityTheory Real Classical JointTest Spec
open Finset hiding image
open scoped ENNReal RealInnerProductSpace
variable {α ι : Type}

/-! ## Draws that may fail -/
/-- Keeps `x` with the chance `e^(-y)`, or for certain if `y ≤ 0`. -/
def keep (y : ℝ) (x : α) : PMF (Option α) := do
  pure (if ← PMF.bernoulli (min (exp (-y)).toNNReal 1) (min_le_right ..) then some x else none)
/-- Independent draws, which fail if one fails. -/
def every [Fintype ι] (p : ι → PMF (Option α)) : PMF (Option (ι → α)) :=
  (indep p).map fun x => if h : ∀ i, (x i).isSome then some fun i => (x i).get (h i) else none
/-- A draw with masses in proportion to `w`. -/
def weighted [Inhabited α] (w : α → ℝ≥0∞) : PMF α := if h : ∑' x, w x ≠ 0 ∧ ∑' x, w x ≠ ⊤ then .normalize w h.1 h.2 else pure default
/-- At most `r` rounds, and then a draw from `last`. -/
def loop (once : PMF (Option α)) (last : PMF α) : ℕ → PMF α
  | 0 => last
  | r + 1 => do (← once).elim (loop once last r) pure

/-! ## Words for a rotation that sends `a` to `z`

The exact rotation behind the words is a product of factors, and factor `t` sends place `t` to the direction of vector `t`. So this direction has the
cosine `a_t / ‖a'‖` with `z'`, once the factors before `t` are removed from `z`. Here `a'` and `z'` are the parts from place `t` on. -/
def direction (v : Vec 257) : Vec 257 := ‖v‖⁻¹ • v
/-- The unit vector at the cosine `u` to `z`, in the plane of `z` and `g`. -/
def toward (z : Vec 257) (u : ℝ) (g : Vec 257) : Vec 257 :=
  u • direction z + √(1 - u ^ 2) • direction (g - ⟪direction z, g⟫ • direction z)
/-- The values behind the 129 pairs of one vector. -/
abbrev Normals := Fin 258 → ℝ
/-- The first `257 - t` values, on the places from `t` on. -/
def placed (t : Fin 257) (g : Normals) : Vec 257 := WithLp.toLp 2 fun i => if t ≤ i then g ⟨i - t, by omega⟩ else 0
/-- Normal values, given the rule on norms with room for the errors of the programs. -/
def long (t : Fin 257) : Measure Normals :=
  (Measure.pi fun _ => gaussianReal 0 1)[|{g | √(257 - t : ℕ) / 2 * (1 - 2.2 / 2 ^ 29) ≤ ‖placed t g‖}]
/-- The first 64 bits of the two reals from which the method of Box and Muller gives each pair. -/
def words (g : Normals) (j : Fin 129) : Words :=
  let x := g ⟨2 * j, by omega⟩; let y := g ⟨2 * j + 1, by omega⟩
  (Fin.ofNat _ ⌊2 ^ 64 * exp (-(x ^ 2 + y ^ 2) / 2)⌋₊, Fin.ofNat _ ⌊2 ^ 64 * Int.fract (Complex.arg ⟨x, y⟩ / (2 * π))⌋₊)
variable (a : Vec 257)
/-- The part from place `t` on. -/
def onward (t : Fin 257) : Vec 257 := WithLp.toLp 2 fun i => if t ≤ i then a i else 0
/-- Vector `t` is turned to its cosine. It keeps its norm, and the values that it does not read stay. The test and the cosine read `a` alone, whose
entries are integers over `2¹²`. -/
def aimed (z : Vec 257) (t : Fin 257) (g : Normals) : Normals := if onward a t = 0 then g else fun k =>
  if h : t.val + k < 257 then ‖placed t g‖ * toward (onward z t) (a t / ‖onward a t‖) (placed t g) ⟨t + k, h⟩ else g k
/-- `z` after the first reflections, each with the sign that the program computes from the words. -/
def peeled (z : Vec 257) (g : Fin 257 → Normals) : ℕ → Vec 257
  | 0 => z
  | n + 1 => let t := Fin.ofNat 257 n; let z' := peeled z g n; let y := aimed a z' t (g t)
    (ℝ ∙ (placed t y + EuclideanSpace.single t (Spec.sign (fun _ => words y) t * ‖placed t y‖)))ᗮ.reflection z'
def extended (z : Vec 257) (g : Fin 257 → Normals) : Rotation.spec.Word := fun t => words (aimed a (peeled a z g t) t (g t))
/-- Both rules of the stream keep the words. -/
def Stays (ω : Rotation.spec.Word) : Prop :=
  ∀ t, (∀ j, 2 ^ 28 ≤ (ω t j).1.val) ∧ (257 - t.val : ℤ) * 2 ^ 56 ≤ 4 * ∑ i, vector t (ω t) i ^ 2

/-! ## One cheater, on the side `σ = ±1` and at the tilt `t` -/
section
variable (ρ : Row) (c : Chal) (σ : ℤ) (t : ℝ) (x : Entry)
/-- The largest value of `σ` times the score that the cheater can prove, in units. -/
def utmost (w : Twist .spec) : ℤ :=
  let score (r : ℕ → ℤ) := -ρ.half - ρ.m₀ * r (x.shell w) * x.top ρ w c
  max (σ * score lowEnd) (σ * score highEnd) + slack
/-- `-σ k` for the cheater's own `k = (κ c, ς)`, and its direction `a`, on the real scale. -/
def padded : Vec 257 := WithLp.toLp 2 fun i =>
  -σ * Fin.snoc (α := fun _ => ℤ) (polyMul (selfAdjoint x.κ) c) (x.room ρ c).sqrt i / ρ.scale
def dir : Vec 257 := WithLp.toLp 2 fun i => x.a i / 2 ^ 12
/-- A bound on that value in nats, from two shifts and the cosine `u` of `-σ k` with `O* a`. The margin holds the slack, the distance of `O°` from `O*` and all but
rare roundings. -/
def bound (y : (ZMod 32 × ZMod 32) × ℝ) : ℝ :=
  let s := shell (x.j + y.1.1) (x.j' + y.1.2)
  excess (lowEnd s / 2 ^ 10) (highEnd s / 2 ^ 10) (‖padded ρ c σ x‖ * ‖dir x‖ * y.2) + 0.0037 + ρ.B / 11 - σ * ρ.B ^ 2 / 2
/-- Shifts and cosine with their true distribution. -/
def shape : Measure ((ZMod 32 × ZMod 32) × ℝ) := (Glaze.unif _).prod (projLaw 256 1)
/-- A twist with the weight `e^(t · utmost)`: tilted shifts and cosine, the words, the coins of the rounding, and a coin that passes from the bound to the value. -/
def turned : PMF (Option (Twist .spec)) :=
  mix ((shape.tilted fun y => t * bound ρ c σ x y).prod ((stdGaussian (Vec 257)).prod (Measure.pi long))) fun (y, g₀, g) => do
    let w : Twist .spec := ⟨extended (dir x) (‖dir x‖ • toward (padded ρ c σ x) y.2 g₀) g, ← Common.unif _, y.1.1, y.1.2⟩
    if Stays w.word then keep (t * (bound ρ c σ x y - utmost ρ c σ x w * unit)) w else pure none
def turnedMass : ℝ≥0∞ := ∫⁻ y, .ofReal (exp (t * bound ρ c σ x y)) ∂shape
end

/-! ## The opened sum -/
variable (ρ : Row)
/-- An uncut score `n` with the weight `e^(s n)`: a normal value with a shifted mean, its dither, and a coin for the dither. -/
def leaning (s : ℝ) : PMF (Option ℤ) := mix (gaussianReal ((s - 1 / 2) * ρ.B ^ 2) (ρ.B ^ 2).toNNReal) fun θ => do
  let n ← dithered θ; keep (|s| * 0.0012 - s * (n * unit - θ)) n
def leaningMass (s : ℝ) : ℝ≥0∞ := .ofReal (exp ((s ^ 2 - s) * ρ.B ^ 2 / 2 + |s| * 0.0012))
/-- The sum of `h` scores with a radius beyond the ends, first at the place `i`. -/
def outside (h : ℕ) : PMF (Option ℤ) := do
  let i ← interval 0 (h - 1)
  let n ← each h fun j => freeScore ρ (if (j : ℤ) = i then (chiLaw 257)[|(Set.Ico (endAt 0) (endAt 63))ᶜ] else chiLaw 257)
  pure (if ∀ j : Fin h, (j : ℤ) < i → ¬ (n j).2 then some (∑ j, (n j).1) else none)
/-- The point `K ln 2 + ε_J` in units, and its mass for `K` in `I` with the weight `e^(s E)`. -/
def point (y : ℤ × Fin 128) : ℤ := y.1 * (3 * 2 ^ 37) + combIntegers.getD y.2 0
def pointMass (I : Set ℤ) (s : ℝ) (y : ℤ × Fin 128) : ℝ≥0∞ :=
  if y.1 ∈ I then 2 ^ (-(y.1 + 1)) / 128 * .ofReal (exp (s * (point y * unit))) else 0

/-! ## The loop -/
/-- The proposal for a part of the lack: the side, the tilt, the range of `K`, and the sum of the honest scores with its mass. -/
structure Proposal where (σ : ℤ) (t : ℝ) (I : Set ℤ) (scores : PMF (Option ℤ)) (scoresMass : ℝ≥0∞)
/-- The tilt, `Λ/((T' + 1) B²)` rounded down. -/
def tilt : ℕ := 100000 * ρ.level / ((ρ.T' + 1) * ρ.bt ^ 2)
/-- `f₁`, `f₂` and `f₃`. -/
def proposal (h : ℕ) : Fin 3 → Proposal :=
  let added (s : ℝ) := (every fun _ : Fin h => leaning ρ s).map (Option.map (∑ i, · i))
  ![⟨1, tilt ρ, Set.Iio 0, added (tilt ρ), leaningMass ρ (tilt ρ) ^ h⟩, ⟨-1, tilt ρ, Set.Ici ρ.chain, added (-tilt ρ), leaningMass ρ (-tilt ρ) ^ h⟩,
    ⟨1, 0, Set.Ico 0 ρ.chain, outside ρ h, h * 2⁻¹ ^ 77⟩]
variable {ρ} (C : Finset (Party ρ)) (e : Party ρ → Option Entry) (c : Chal)
/-- The first or the last point of the window. -/
def Proposal.edge (P : Proposal) (ρ : Row) : ℤ := if P.σ = 1 then ρ.start else ρ.start + Row.window - 1
/-- The mass of a proposal, short of a factor that all parts share, which the chance of kept words gives. -/
def Proposal.mass (P : Proposal) : ℝ≥0∞ := (∑' y, pointMass P.I (P.σ * P.t) y) * P.scoresMass *
  (∏ l ∈ C, (e l).elim 1 (turnedMass ρ c P.σ P.t)) * .ofReal (exp (-(P.σ * P.t * (P.edge ρ * unit))))
/-- The draws of a part, the test on integers, and the coin that undoes the tilt. -/
def Proposal.draw (P : Proposal) : OptionT PMF ((Party ρ → Twist .spec) × ℤ) := do
  let y ← OptionT.lift (weighted (pointMass P.I (P.σ * P.t)))
  let n ← OptionT.mk P.scores
  let ω ← OptionT.mk (every fun l => if l ∈ C then (e l).elim (pure none) (turned ρ c P.σ P.t) else some <$> Rotation.spec.twist)
  let v := point y + n
  let gap := P.σ * (v - P.edge ρ) + if P.σ = 1 then most C e ω c else -least C e ω c
  if Provable C e ω c ∧ 0 ≤ gap then OptionT.mk (keep (P.t * (gap * unit)) (ω, v)) else OptionT.mk (pure none)
/-- A round picks a part by the masses. -/
def oneRound (h : ℕ) : PMF (Option ((Party ρ → Twist .spec) × ℤ)) := do
  ((proposal ρ h (← weighted fun j => (proposal ρ h j).mass C e c)).draw C e c).run
/-- **The sampler**, with at most `r` rounds. -/
def sampler (ρ : Row) (r : ℕ) (C : Finset (Party ρ)) (e : Party ρ → Option Entry) (c : Chal) (h : ℕ) : PMF ((Party ρ → Twist .spec) × ℤ) :=
  loop (oneRound C e c h) (plain ρ .spec h) r

/-! ## The claims -/
/-- **The sampler covers the weights**, at the `Z` of the figures. The first part of the remainder falls with the number of rounds, and it is under
`2⁻⁴⁴⁰` at `2¹⁹` rounds. The second part pays for roundings and dithers beyond the margins. -/
def Serves : Prop := ∀ ρ ∈ rows, ∀ r, CoversUpTo (1 + 0.274 / 2 ^ 72) (0.274 / 2 ^ 72 * (1 - 2⁻¹ ^ 11) ^ r + 2⁻¹ ^ 273) (sampler ρ r)
/-- **A round accepts** with at least `2⁻¹¹` times the share that the weights take of `Z - 1`, and the values that it accepts have masses in proportion to
the weights, but for a part of mass `2⁻²⁷³`. -/
def Accepts : Prop := ∀ ρ ∈ rows, ∀ (C : Finset (Party ρ)) h e c, ρ.fewest ≤ h → h ≤ ρ.m → h + #C = ρ.T' → Fit c →
  ∃ M ≤ ENNReal.ofReal (2 ^ 11 * (0.274 / 2 ^ 72)), (∀ x, M * oneRound C e c h (some x) ≤ weight C e c h x) ∧
    ∑' x, weight (R := .spec) C e c h x ≤ M * ∑' x, oneRound C e c h (some x) + 2⁻¹ ^ 273
/-- A round with errors: it gives each value at least the mass of `p` over `1 + 2⁻¹¹`, and it accepts at most `1 + 2⁻¹¹` times as often, each but for `2⁻²¹²`. -/
def Resembles (p' p : PMF (Option α)) : Prop :=
  ∑' x, (p (some x) - (1 + 2⁻¹ ^ 11) * p' (some x)) ≤ 2⁻¹ ^ 212 ∧ ∑' x, p' (some x) ≤ (1 + 2⁻¹ ^ 11) * ∑' x, p (some x) + 2⁻¹ ^ 212
/-- **Rounds with such errors still serve**, at the same `Z` and with any last draw. -/
def Tolerates : Prop := ∀ ρ ∈ rows, ∀ (once : _ → _ → _ → _ → _) (last : _ → _ → _ → _ → _),
  (∀ C h e c, ρ.fewest ≤ h → h ≤ ρ.m → h + #C = ρ.T' → Fit c → Resembles (once C e c h) (oneRound (ρ := ρ) C e c h)) → ∀ r,
  CoversUpTo (1 + 0.274 / 2 ^ 72) (0.274 / 2 ^ 72 * (1 - 2⁻¹ ^ 12) ^ r + 2⁻¹ ^ 272) fun C e c h => loop (once C e c h) (last C e c h) r
/-- **The premise on heavy draws is met** in each claim that takes `Setting.Specified`, for the printed rotation and `2¹⁹` rounds or more. -/
def Specifies : Prop := ∀ ρ ∈ rows, ∀ (Δ : Dealer ρ) rules r (n : Numbers), 2 ^ 19 ≤ r → Δ.OnRows → Δ.Sound n.R → n.extracted.realized.AtCaps →
  2⁻¹ ^ 272 ≤ n.spill → Setting.Specified ⟨ρ, .spec, Δ, rules, fun t => sampler (Δ.row t) r⟩ n
/-- **The same for rounds with errors**, from `2²⁰` rounds on and at the remainder `2⁻²⁷¹`. -/
def SpecifiesNear : Prop := ∀ ρ ∈ rows, ∀ (Δ : Dealer ρ) (once : ℕ → _ → _ → _ → _ → _) (last : ℕ → _ → _ → _ → _ → _),
  (∀ t C h e c, (Δ.row t).fewest ≤ h → h ≤ ρ.m → h + #C = (Δ.row t).T' → Fit c → Resembles (once t C e c h) (oneRound (ρ := Δ.row t) C e c h)) →
  ∀ rules r (n : Numbers), 2 ^ 20 ≤ r → Δ.OnRows → Δ.Sound n.R → n.extracted.realized.AtCaps → 2⁻¹ ^ 271 ≤ n.spill →
  Setting.Specified ⟨ρ, .spec, Δ, rules, fun t C e c h => loop (once t C e c h) (last t C e c h) r⟩ n
/-- **The bound in print with this sampler.** No premise on heavy draws is left in it. The reductions are written out but for the dealer's cut and
shape and the rules of steering, which stay free. At `Qa = 2⁷²` the remainder costs `2⁻²⁰⁰`. -/
def WithSampler : Prop := ∀ ρ ∈ rows, ∀ (Δ : Dealer ρ) rules r, 2 ^ 19 ≤ r → let Γ : Setting := ⟨ρ, .spec, Δ, rules, fun t => sampler (Δ.row t) r⟩
  ∀ (C : Finset (Party ρ)) (n : Numbers) Qr (U : PieceSet ρ) j A,
  Δ.OnRows → Δ.Sound n.R → n.extracted.realized.AtCaps → C ⊆ U.1 → Counted₃ (Γ := Γ) n A → n.total ≤ 2 ^ 180 →
  let B := forger n.extracted.realized C U j (realize C n.Qa n.Qs Qr (extracting C n.Qa n.Qs Qr A))
  advantage₃ C n Qr A ≤ n.total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 161 +
    2 ^ (0.48 : ℝ) * n.R * max (2⁻¹ ^ 192) (hardness U B + n.Qa / 2 ^ 272 + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.extracted.realized.calls + (64 * (n.L + 1) + 2) * n.Qa)
/-- **Control.** With no round the plain draw is left, and it does not serve: on row 13, at 17 of 25 with 18 signers, it leaves out a mass above `2⁻²⁰⁰`. -/
def PlainFails : Prop := ¬ CoversUpTo (1 + 0.274 / 2 ^ 72) (2⁻¹ ^ 200) (sampler rows[21] 0)

end Glaze.Game.Heavy
