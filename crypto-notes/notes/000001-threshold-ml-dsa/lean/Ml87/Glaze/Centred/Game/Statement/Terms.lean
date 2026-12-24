import Ml87.Glaze.Centred.Game.Statement.Protocol
-- A copy of `Glaze.Centred.Game.Statement.Terms` at the constants of ML-DSA-87.
/-! # Glaze: what the toss and the window leave to chance

Four figures enter the bound on forgery (`Chances`). Each is a bound on a probability or a mass for one attempt, with no adversary in
it. The simulator's joint draw of toss and opened sum (`tilted`) takes any sampler that covers the same masses. The letters are those of lemmas 5,
8 (d) and 9 of proofs/glaze.md. The largest and the least total of the cheaters are read off the relation in integers. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open MeasureTheory Classical JointTest
open Finset hiding image
open scoped ENNReal
variable (ρ : Row)

/-! ## The opened sum `v` of `h` honest scores and the coin -/
/-- The radius of an honest latent: a uniform pair of indices names its shell. -/
def shells : Measure ℝ := ∑ j : ZMod 32 × ZMod 32, (1024 : ℝ≥0∞)⁻¹ • within (shell j.1 j.2)
/-- A score that reads no key: `-ϱ B u - B²/2` with its dither, for one coordinate `u` of a uniform direction. The bit says that the
radius lies beyond the ends of the shells. -/
def freeScore (radius : Measure ℝ) : PMF (ℤ × Bool) := mix (radius.prod (sphereLaw 257)) fun p =>
  (·, decide (p.1 ∉ Set.Ico (endAt 0) (endAt 63))) <$> dithered (-(p.1 * ρ.B * p.2 0) - ρ.B ^ 2 / 2)
/-- The sum of `h` such scores, and whether some radius lies beyond the ends. -/
def freeSum (radius : Measure ℝ) (h : ℕ) : PMF (ℤ × Bool) :=
  (each h fun _ => freeScore ρ radius).map fun n => (∑ i, (n i).1, ∃ i, (n i).2)
/-- The true distribution of `v`, with the bit of the coin. -/
def total (h : ℕ) : PMF (ℤ × Bool) := do let n ← freeSum ρ shells h; let E ← ρ.coin; pure (E.1 + n.1, E.2)
/-- The terms of `E_∞` with `K` in `I`, after scores with the masses `μ`. -/
def terms (I : Set ℤ) (μ : ℤ → ℝ≥0∞) (v : ℤ) : ℝ≥0∞ :=
  ∑' K : I, ∑ J : Fin 128, 2 ^ (-(K.1 + 1)) / 128 * μ (v - K.1 * (3 * 2 ^ 37) - combIntegers.getD J 0)
/-- The masses of `h` scores with uncut radii, and their part with a radius beyond the ends. -/
def uncut (h : ℕ) (n : ℤ) : ℝ≥0∞ := (freeSum ρ (chiLaw 257) h).map (·.1) n
def beyond (h : ℕ) (n : ℤ) : ℝ≥0∞ := freeSum ρ (chiLaw 257) h (n, true)
/-- `f_∞`, the ideal mass of `v`. -/
def top (h : ℕ) : ℤ → ℝ≥0∞ := terms Set.univ (uncut ρ h)
/-- The lack, for cheaters' totals between `lo` and `hi`: `f₁ + f₃` from `Λ - hi` on, and `f₂` below `Λ + W - lo`. -/
def lack (h : ℕ) (hi lo v : ℤ) : ℝ≥0∞ :=
  (if ρ.start - hi ≤ v then terms (Set.Iio 0) (uncut ρ h) v + terms (Set.Ico 0 ρ.chain) (beyond ρ h) v else 0) +
  if v < ρ.start + Row.window - lo then terms (Set.Ici ρ.chain) (uncut ρ h) v else 0

/-! ## The cheaters `C` of an attempt -/
variable {ρ} {R : Rotation} (C : Finset (Party ρ)) (e : Party ρ → Option Entry) (ω : Party ρ → Twist R) (c : Chal)
/-- Each cheater has entered values on which a proof can hold. -/
def Provable : Prop := ∀ l ∈ C, ∃ x ∈ e l, x.InRange ρ (ω l) c
/-- The score of a cheater at the radius `r`, short of the slack. -/
def scoreAt (l : Party ρ) (r : ℕ → ℤ) : ℤ := (e l).elim 0 fun x => -ρ.half - ρ.m₀ * r (x.shell (ω l)) * x.top ρ (ω l) c
/-- `a⁺` and `a⁻`, the largest and the least total that the cheaters can prove. -/
def most : ℤ := ∑ l ∈ C, (max (scoreAt e ω c l lowEnd) (scoreAt e ω c l highEnd) + slack)
def least : ℤ := ∑ l ∈ C, (min (scoreAt e ω c l lowEnd) (scoreAt e ω c l highEnd) - slack)
/-- The public test: each cheater's score and radius meet the relation, and the total lies in the window modulo `P`. -/
def Passes (v : ℤ) (π : Party ρ → Score × ℤ) : Prop :=
  (∀ l ∈ C, ∃ x ∈ e l, x.Proves ρ (ω l) c (π l).2 (π l).1) ∧ ρ.InWindow (v + ∑ l ∈ C, (π l).1)
/-- `v` lies in `𝒲 = [Λ - a⁺, Λ + W - a⁻)`. -/
def Safe (v : ℤ) : Prop := Provable C e ω c ∧ ρ.start - most C e ω c ≤ v ∧ v < ρ.start + Row.window - least C e ω c
/-- The twists of all parties for one attempt. -/
def tossed (ρ : Row) (R : Rotation) : PMF (Party ρ → Twist R) := indep fun _ => R.twist
/-- The weight of the heavy draw: the chance of the toss times the lack. -/
def weight (h : ℕ) (x : (Party ρ → Twist R) × ℤ) : ℝ≥0∞ :=
  tossed ρ R x.1 * if Provable C e x.1 c then lack ρ h (most C e x.1 c) (least C e x.1 c) x.2 else 0
/-- Toss and `v` with their true distributions. -/
def plain (ρ : Row) (R : Rotation) (h : ℕ) : PMF ((Party ρ → Twist R) × ℤ) := do pure (← tossed ρ R, (← total ρ h).1)
/-- The simulator's draw: with chance `1/Z` a plain draw, and else a heavy one. -/
def tilted (Z : ℝ) (h : ℕ) (heavy : PMF ((Party ρ → Twist R) × ℤ)) : PMF ((Party ρ → Twist R) × ℤ) := do
  if ← PMF.bernoulli (min (1 / Z).toNNReal 1) (min_le_right ..) then plain ρ R h else heavy
/-- A sampler serves if `Z - 1` times its masses cover the weights. -/
def Covers (Z : ℝ) (heavy : Finset (Party ρ) → (Party ρ → Option Entry) → Chal → ℕ → PMF ((Party ρ → Twist R) × ℤ)) : Prop :=
  ∀ C h e c, ρ.fewest ≤ h → h ≤ ρ.m → h + #C = ρ.T' → Fit c → ∀ x, weight C e c h x ≤ .ofReal (Z - 1) * heavy C e c h x
/-- The same up to a remainder of total mass `s`, which a sampler with caps or rounded masses may leave out. -/
def CoversUpTo (Z s : ℝ) (heavy : Finset (Party ρ) → (Party ρ → Option Entry) → Chal → ℕ → PMF ((Party ρ → Twist R) × ℤ)) : Prop :=
  0 ≤ s ∧ ∀ C h e c, ρ.fewest ≤ h → h ≤ ρ.m → h + #C = ρ.T' → Fit c → ∃ spill : (Party ρ → Twist R) × ℤ → ℝ≥0∞,
    (∀ x, weight C e c h x ≤ .ofReal (Z - 1) * heavy C e c h x + spill x) ∧ ∑' x, spill x ≤ .ofReal s
/-- The sampler of each row serves at this row. -/
def Setting.Covered (Γ : Setting) (Z s : ℝ) : Prop := ∀ t, CoversUpTo (ρ := Γ.row t) Z s (Γ.heavy t)
/-- The exact heavy draw, with masses in proportion to the weights. -/
def exactly (ρ : Row) (R : Rotation) (C : Finset (Party ρ)) (e : Party ρ → Option Entry) (c : Chal) (h : ℕ) :
    PMF ((Party ρ → Twist R) × ℤ) :=
  if m : ∑' x, weight C e c h x ≠ 0 ∧ ∑' x, weight (R := R) C e c h x ≠ ⊤ then .normalize _ m.1 m.2 else plain ρ R h

/-- An honest party cannot prove its score: toss, direction, indices, radius and score miss the relation. -/
def failure (ρ : Row) (R : Rotation) (κ : Fin 128 → ℤ) (c : Chal) : PMF Prop := do
  let w ← R.twist; let p ← listed κ
  let r ← look ((p.2.prod (within (p.1.shell w))).map fun y => (y.2, y.2 • R.exact w.word y.1)) fun y => pure (round (2 ^ 10 * y.1))
  let n ← scored ρ 0 κ (r.2.map (·.2)) c
  pure (¬ p.1.Proves ρ w c r.1 n)

/-- The four figures, for all numbers `h` of honest signers that can occur, all entries and all admissible challenges. A set of `T'` signers
has at least `T' - T + 1` and at most `m` members outside a set of `T - 1` parties. -/
structure Chances (ρ : Row) (R : Rotation) (Z tail fail long : ℝ) : Prop where
  ranges : 1 ≤ Z ∧ 0 ≤ tail ∧ 0 ≤ fail ∧ 0 ≤ long
  /-- `Z - 1` bounds the mean mass of the lack (lemma 9 (b)). -/
  lack : ∀ (C : Finset (Party ρ)) h e c, ρ.fewest ≤ h → h ≤ ρ.m → h + #C = ρ.T' → Fit c → ∑' x, weight (R := R) C e c h x ≤ .ofReal (Z - 1)
  /-- The test passes by a wrap modulo `P` (lemma 8 (d)). -/
  tail : ∀ (C : Finset (Party ρ)) h e c, ρ.fewest ≤ h → h ≤ ρ.m → h + #C = ρ.T' → Fit c →
    mean (tossed ρ R) (fun ω => mean (total ρ h) fun v => ind ((∃ π, Passes C e ω c v.1 π) ∧ ¬ (v.2 ∧ Safe C e ω c v.1))) ≤ .ofReal tail
  /-- An honest proof fails (lemma 8 (d)). -/
  fail : ∀ κ c, Short κ → Fit c → ∑ t, polyMul (selfAdjoint κ) c t ^ 2 ≤ ρ.b ^ 2 → failure ρ R κ c True ≤ .ofReal fail
  /-- An entry of an honest direction needs a fifth digit. -/
  long : ∀ κ, (listed κ).map (fun p => ¬ p.1.Fits) True ≤ .ofReal long
/-- **The exact heavy draw serves.** -/
def ExactCovers : Prop := ∀ ρ R Z tail fail long, Chances ρ R Z tail fail long → Covers Z (exactly ρ R)

end Glaze.Game
