import Ml87.Glaze.Centred.Game.Statement.Terms
import Ml87.Glaze.Groups.Statement.Protocol
import Ml87.Glaze.Joined.Statement.Core
-- A copy of `Ml87.Glaze.Joined.Statement.Terms` for keys on small groups.
/-! # The joined form: what the toss and the window leave to chance

Section 6 of proofs/glaze-joined.md. Three figures on one attempt enter the bound (`Chances`), and `Releases` bounds the weight of a release. None has an adversary in it. The simulator's draw for a
block (`tilted`) takes any sampler for one attempt that covers the same masses. The largest and the least total of the cheaters are read off the relation in integers. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open MeasureTheory Classical Function JointTest
open Finset hiding image
open scoped ENNReal
variable (L : Line)

/-! ## The opened sum `v` of `h` honest scores and the coin -/
/-- A score that reads no key: `C_t - ϱ B u - t ϱ²/2` with its dither, for one coordinate `u` of a uniform direction. The bit says that the radius lies beyond the ends of the shells. -/
def freeScore (radius : Measure ℝ) : PMF (ℤ × Bool) := mix (radius.prod (sphereLaw 257)) fun p =>
  (·, decide (p.1 ∉ Set.Ico (endAt 0) (endAt 63))) <$> dithered (L.Ct - p.1 * L.B * p.2 0 - L.t * p.1 ^ 2 / 2)
/-- The sum of `h` such scores, and whether some radius lies beyond the ends. -/
def freeSum (radius : Measure ℝ) (h : ℕ) : PMF (ℤ × Bool) := (each h fun _ => freeScore L radius).map fun n => (∑ i, (n i).1, ∃ i, (n i).2)
/-- The true distribution of `v`, with the bit of the coin. -/
def total (h : ℕ) : PMF (ℤ × Bool) := do let n ← freeSum L shells h; let E ← L.coin; pure (E.1 + n.1, E.2)
/-- The terms of `E_∞` with `K` in `I`, after scores with the masses `μ`. -/
def terms (I : Set ℤ) (μ : ℤ → ℝ≥0∞) (v : ℤ) : ℝ≥0∞ := ∑' K : I, 2 ^ (-(K.1 + 1)) * mean L.tooth fun e => μ (v - K.1 * (3 * 2 ^ 37) - e)
/-- The masses of `h` scores with uncut radii, and their part with a radius beyond the ends. -/
def uncut (h : ℕ) (n : ℤ) : ℝ≥0∞ := (freeSum L (chiLaw 257) h).map (·.1) n
def beyond (h : ℕ) (n : ℤ) : ℝ≥0∞ := freeSum L (chiLaw 257) h (n, true)
/-- `f_∞`, the ideal mass of `v`. -/
def top (h : ℕ) : ℤ → ℝ≥0∞ := terms L Set.univ (uncut L h)
/-- The lack, for cheaters' totals between `lo` and `hi`: `f₁ + f₃` from `Λ - hi` on, and `f₂` below `Λ + W - lo`. -/
def lack (h : ℕ) (hi lo v : ℤ) : ℝ≥0∞ :=
  (if L.start - hi ≤ v then terms L (Set.Iio 0) (uncut L h) v + terms L (Set.Ico 0 L.chain) (beyond L h) v else 0) +
  if v < L.start + Row.window - lo then terms L (Set.Ici L.chain) (uncut L h) v else 0

/-! ## The cheaters `C` of an attempt -/
variable {ι : Type} [Fintype ι] {R : Rotation} (C : Finset ι) (e : ι → Option Entry) (ω : ι → Twist R) (c : Chal)
/-- Each cheater has entered values on which a proof can hold. -/
def Provable : Prop := ∀ l ∈ C, ∃ x ∈ e l, x.InRange L (ω l) c
/-- The scores of a cheater at the radii of its shell, short of the slack. -/
def scores (l : ι) : Set ℤ := {y | ∃ x ∈ e l, ∃ r ∈ Set.Icc (lowEnd (x.shell (ω l))) (highEnd (x.shell (ω l))), y = x.score L (ω l) c r}
/-- `a⁺` and `a⁻`, the largest and the least total that the cheaters can prove. -/
def most : ℤ := ∑ l ∈ C, (sSup (scores L e ω c l) + L.slack)
def least : ℤ := ∑ l ∈ C, (sInf (scores L e ω c l) - L.slack)
/-- The public test: each cheater's score and radius meet the relation, and the total lies in the window modulo `P`. -/
def Passes (v : ℤ) (π : ι → Score × ℤ) : Prop := (∀ l ∈ C, ∃ x ∈ e l, x.Proves L (ω l) c (π l).2 (π l).1) ∧ L.InWindow (v + ∑ l ∈ C, (π l).1)
/-- `v` lies in `𝒲 = [Λ - a⁺, Λ + W - a⁻)`. -/
def Safe (v : ℤ) : Prop := Provable L C e ω c ∧ L.start - most L C e ω c ≤ v ∧ v < L.start + Row.window - least L C e ω c
/-- The twists of all parties for one attempt, and the weight of the heavy draw: the chance of these twists times the lack. -/
def tossed (ι : Type) [Fintype ι] (R : Rotation) : PMF (ι → Twist R) := indep fun _ => twisting R
def weight (h : ℕ) (x : (ι → Twist R) × ℤ) : ℝ≥0∞ :=
  tossed ι R x.1 * if Provable L C e x.1 c then lack L h (most L C e x.1 c) (least L C e x.1 c) x.2 else 0
/-- A sampler for heavy draws of one attempt, from the cheaters, their entries, the challenge and the count of honest signers. -/
abbrev Heavy (ι : Type) (R : Rotation) := Finset ι → (ι → Option Entry) → Chal → ℕ → PMF ((ι → Twist R) × ℤ)
/-- The counts of honest signers that can occur: a set of `T'` signers has at least `T' - T + 1` and at most `m` members outside a set of `T - 1` parties. -/
def Line.Crew (L : Line) (C : Finset ι) (h : ℕ) : Prop := L.fewest ≤ h ∧ h ≤ L.m ∧ h + #C = L.T'
/-- A sampler serves if `Z - 1` times its masses cover the weights, up to a remainder of total mass `s`. -/
def Covers (Z s : ℝ) (heavy : Heavy ι R) : Prop :=
  0 ≤ s ∧ ∀ C h e c, L.Crew C h → Fit c → ∃ spill : (ι → Twist R) × ℤ → ℝ≥0∞,
    (∀ x, weight L C e c h x ≤ .ofReal (Z - 1) * heavy C e c h x + spill x) ∧ ∑' x, spill x ≤ .ofReal s
/-- The exact heavy draw, with masses in proportion to the weights. It has no program. -/
def exactly (R : Rotation) : Heavy ι R := fun C e c h =>
  if m : ∑' x, weight L C e c h x ≠ 0 ∧ ∑' x, weight (R := R) L C e c h x ≠ ⊤ then .normalize _ m.1 m.2 else do pure (← tossed ι R, (← total L h).1)

/-! ## The draw for a block -/
/-- The toss of a block of `K` attempts. -/
def spun (ι : Type) [Fintype ι] (R : Rotation) (K : ℕ) : PMF (ι → Spin R) := indep fun _ => spinning R K
/-- The second half of Game 8. With the chance `1/Z_b`, for `Z_b = 1 + K (Z - 1)`, toss and sums have their true distributions. Otherwise one attempt `k` is picked uniformly, and a heavy draw gives the
rotations, the shifts of `k` and its sum. -/
def tilted (Z : ℝ) (h K : ℕ) (heavy : ℕ → Chal → PMF ((ι → Twist R) × ℤ)) (picks : Fin K → Option Chal) : PMF ((ι → Spin R) × (Fin K → ℤ)) := do
  let ω ← spun ι R K; let v ← each K fun _ => (total L h).map (·.1)
  if ← PMF.bernoulli (min (1 / (1 + K * (Z - 1))).toNNReal 1) (min_le_right ..) then pure (ω, v) else
  if hK : 0 < K then
    let k ← PMF.uniformOfFinset (univ : Finset (Fin K)) ⟨⟨0, hK⟩, mem_univ _⟩
    (picks k).elim (pure (ω, v)) fun c => (heavy k c).map fun y => (fun l => ((y.1 l).1, update (ω l).2 k (y.1 l).2), update v k y.2)
  else pure (ω, v)

/-! ## The figures -/
/-- An honest party cannot prove its score: toss, direction, indices, radius and score miss the relation. -/
def failure (R : Rotation) (κ : Fin 128 → ℤ) (c : Chal) : PMF Prop := do
  let w ← twisting R; let p ← listed κ; let r ← radius p w; let n ← scored L 0 κ r.2 c
  pure (¬ p.1.Proves L w c r.1 n)
/-- Three figures, for all counts `h` of honest signers that can occur, all entries and all admissible challenges. -/
structure Chances (R : Rotation) (Z tail fail : ℝ) : Prop where
  ranges : 1 ≤ Z ∧ 0 ≤ tail ∧ 0 ≤ fail
  /-- `Z - 1` bounds the mean mass of the lack (lemma A12 (b)). -/
  lack : ∀ (C : Finset (Party L.toRow)) h e c, L.Crew C h → Fit c → ∑' x, weight (R := R) L C e c h x ≤ .ofReal (Z - 1)
  /-- The test passes by a wrap modulo `P` (the cuts on totals in Game 7). -/
  tail : ∀ (C : Finset (Party L.toRow)) h e c, L.Crew C h → Fit c →
    mean (tossed _ R) (fun ω => mean (total L h) fun v => ind ((∃ π, Passes L C e ω c v.1 π) ∧ ¬ (v.2 ∧ Safe L C e ω c v.1))) ≤ .ofReal tail
  /-- An honest proof fails (lemma A2 (c)). -/
  fail : ∀ κ c, Short κ → Fit c → ∑ t, polyMul (selfAdjoint κ) c t ^ 2 ≤ L.b ^ 2 → failure L R κ c True ≤ .ofReal fail
/-- Nonce and score of one signer with the rest `x/D`, and the nonces of a crew with `v` and the bit of the coin. -/
def attempt (A : Mat) (x : Pair) (κ : Fin 128 → ℤ) (w : Twist R) (c : Chal) : PMF (Pair × ℤ) := do
  let p ← listed κ; let d ← committed L A x p w; pure (d.2, ← scored L x κ d.1.2 c)
def jointly (A : Mat) (x : ι → Pair) (κ : ι → Fin 128 → ℤ) (w : ι → Twist R) (c : Chal) : PMF ((ι → Pair) × ℤ × Bool) := do
  let d ← indep fun i => attempt L A (x i) (κ i) (w i) c; let E ← L.coin
  pure (fun i => (d i).1, E.1 + ∑ i, (d i).2, E.2)
/-- `e_s`, and `Λ_r / Q_s`, the price of one release at the order `α` with at most `m` honest signers. The factor 8 is that of Lemma A11 (e) of proofs/glaze-joined.md for the comb of 64; for the comb of 128 the lemma has the smaller 3. -/
def es : ℝ := smoothFactor (2⁻¹ ^ 110)
def price (α : ℝ) (m : ℕ) : ℝ := 0.51 * α * (2 ^ (-40.5 : ℝ)) ^ 2 + 8 * m * 2⁻¹ ^ 77
/-- **Lemma 5 (c) on the widened scores** (lemmas W1, W2 and A11 (a), (b) and (e)). Under a matrix with even cosets, for rests that pass the check and a crew of a size that can occur, a pass is a rejection
step off a set `B` of nonces of chance `rare`, up to a weight whose moment of order `α` is small. -/
def Line.Releases (L : Line) (rare : ℝ) : Prop := ∀ (R : Rotation) (ι : Type) [Fintype ι] (A : Mat) (x : ι → Pair) κ (w : ι → Twist R) c (α : ℝ),
  Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 A → (∀ i, L.Passes (x i) (κ i)) → L.fewest ≤ Fintype.card ι → Fintype.card ι ≤ L.m → Fit c → 2 ≤ α → α ≤ 2 ^ 14 →
  let Q (u : ι → Common.Vec 8 Fq) : PMF (ι → Pair) := indep fun i => given (around L.dev L.devZero (-shifted c ((L.D : ℝ)⁻¹ • real (x i)))) (image A · = u i)
  let flat (u : ι → Common.Vec 8 Fq) : ℝ≥0∞ := .ofReal es ^ Fintype.card ι * ∏ i, inside (u i)
  ∃ (Ξ : (ι → Pair) → ℤ → ℝ≥0∞) (B : (ι → Pair) → Prop), (∀ u v, mean (Q u) (Ξ · v ^ α) ≤ .ofReal (Real.exp (α * price α L.m))) ∧
    (∀ y v, ¬ B y → let u i := image A (y i); jointly L A x κ w c (y, v, true) ≤ flat u * top L (Fintype.card ι) v * Q u y * Ξ y v) ∧
    ∀ u, mean (jointly L A x κ w c) (fun z => ind (B z.1 ∧ ∀ i, image A (z.1 i) = u i)) ≤ flat u * .ofReal rare
/-- **The exact heavy draw serves.** -/
def ExactCovers : Prop := ∀ (L : Line) R Z tail fail, Chances L R Z tail fail → Covers L Z 0 (exactly (ι := Party L.toRow) L R)

end Glaze.Game.Joined
