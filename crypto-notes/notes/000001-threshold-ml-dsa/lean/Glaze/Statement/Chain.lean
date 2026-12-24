import Glaze.Statement.Verifiers
import Glaze.Statement.Attempt

/-! # Glaze: the chain of games

`proofs/glaze.md` bounds a forger's chance by a chain of games. This file states the chain as bookkeeping: each game is an
abstract distribution of the verdict "the adversary wins and no abort has occurred", each hop is a named premise with the
term that a lemma there gives it, and the claim is that the hops add up to the theorem's bound (`Chain`), and to that
of its first corollary on samplers in fixed point (`ChainSampled`).

**Nothing here models the protocol, its adversary or a reduction.** So `Chain` is not a proof of unforgeability. It shows
that the printed bound follows from the printed terms. Five hops are written in the form in which a general theorem
applies to them.

* `Dealt`: a dealer who deals until the key check passes costs the factor `R`, one over the chance of a pass.
* `Tossed`: a false total costs `Q_a P⁻⁴`, by `ManyPools`.
* `Masking`: answers under pairwise masks become uniform at no cost, by `Masked`.
* `Tilted` and `Scaled`: the two halves of Game 8 (Lemma 10). A program, which stands for the adversary and for all that
  the two games share, calls a host for each draw in which they differ. Bounds on one call, those of Lemmas 5 (c) and
  9 (a) or of Lemma 9 (c), multiply along the run by `Moment` and `Product`.

That the games of `proofs/glaze.md` have these five forms is a premise, as is each other hop: `Hops` lists them with the lemma that
proves each, there or in `proofs/rime.md` or `proofs/rime-variants.md`. A form names some program and ties it to two chances only, so as a premise it says no more about
Glaze than a relation between these two numbers, and one game in all places meets `Hops`. The content lies in `Moment`,
`Product`, `ManyPools` and `Masked`, which hold for all programs. Hosts and draws are discrete here. Games 5 to 8 of `proofs/glaze.md`
keep real numbers behind rotations and latents, which must be integrated out, or cut to the grid, before these forms
apply. No claim joins `Lack`, `MeanLack` and `OneAttempt`, which are on real nonces, to the premises of `Tilted`.

The advantages are numbers. Which problem each belongs to, and what its reduction costs, is in `proofs/glaze.md`. `Loss`, `SmallTerms`
and `NoAdvantage` check the figures that the proof there reads off the bound, given the computed sizes of `Z` and of the grid's
factor, and the bound on the ripple that `CombFigures` proves for the comb in use. -/
noncomputable section
namespace Glaze
open Common Classical MeasureTheory Real
open scoped ENNReal

/-! ## Lemma 10: the moment of one release, and the product over a run -/

/-- `Λ_r / Q_s = 0.51 α' ε² + 3 h 2⁻⁷⁷`, the price of one release. -/
def releasePrice (α ε : ℝ) (h : ℕ) : ℝ := 0.51 * α * ε ^ 2 + 3 * h * (2 : ℝ)⁻¹ ^ 77

/-- **The moment of one release.** Let `Ξ` meet the three bounds of Lemma 5 (c) with `ε ≤ 2^{-40.5}`, and let the term `τ̄` for
the cut of the radius lie in `[0, h 2^{-67.8}]` with mean at most `2.5 h 2⁻⁷⁷`, for `h ≤ 128` honest signers. Then for each
order `2 ≤ α' ≤ 2²⁸` the mean of `(Ξ (1 + τ̄))^{α'}` is at most `e^{α' Λ_r / Q_s}`. -/
def Moment : Prop := ∀ (Y : Type) [MeasurableSpace Y] (Q : Measure Y) [IsProbabilityMeasure Q] (Ξ τ : Y → ℝ) (α ε : ℝ)
  (h : ℕ), Measurable Ξ → Measurable τ → 2 ≤ α → α ≤ 2 ^ 28 → 0 ≤ ε → ε ≤ (2 : ℝ) ^ (-40.5 : ℝ) → h ≤ 128 →
  NearOne Q Ξ ε → (∀ y, 0 ≤ τ y ∧ τ y ≤ h * (2 : ℝ) ^ (-67.8 : ℝ)) → ∫ y, τ y ∂Q ≤ 2.5 * h * (2 : ℝ)⁻¹ ^ 77 →
  ∫ y, (Ξ y * (1 + τ y)) ^ α ∂Q ≤ exp (α * releasePrice α ε h)

/-- One program against two hosts `g` and `g'` on one type of states. -/
structure Run where
  (Q : Type) (R : Q → Type) (σ : Type)
  /-- The adversary and all that the two games share. It returns the verdict. -/
  prog : Prog Q R Prop
  (g g' : (x : Q) → σ → PMF (R x × σ))
  start : σ
  /-- The calls that open an attempt. -/
  opens : Q → Bool
  /-- The calls that release an attempt. -/
  releases : Q → Bool
  /-- What earlier calls have paid ahead for attempts that are still open, as a factor of at most one. -/
  credit : σ → ℝ≥0∞
  /-- The states in which a host has aborted. -/
  aborted : σ → Prop

namespace Run
variable (r : Run)

/-- A win with no abort, against the first host. -/
def first : PMF Prop := (lawWith r.g r.prog r.start).map fun a => a.1 ∧ ¬ r.aborted a.2
/-- A win with no abort, against the second host. -/
def second : PMF Prop := (lawWith r.g' r.prog r.start).map fun a => a.1 ∧ ¬ r.aborted a.2

/-- The program opens at most `Qa` attempts and releases at most `Qs`, and an abort of the first host is final. At each
call, each mass of the first host on a state with no abort is at most that of the second times the weight `w`, and times `k`
if the call opens an attempt. So either host may abort where the other does not, if the second leaves enough mass to the
answers that go on. A call may pay ahead for a later one:
the credit starts at one, never passes one, and its change enters the bound. In Game 8 the toss pays `Z` for the mass
`f + lack`, and a release draws on it. -/
def Steps (k : ℝ≥0∞) (w : (x : r.Q) → r.σ → r.R x × r.σ → ℝ≥0∞) (Qa Qs : ℕ) : Prop :=
  Law.Calls r.opens r.prog Qa ∧ Law.Calls r.releases r.prog Qs ∧ r.credit r.start = 1 ∧ (∀ s, r.credit s ≤ 1) ∧
  (∀ x s, r.aborted s → ∀ a ∈ (r.g x s).support, r.aborted a.2) ∧
  ∀ x s a, ¬ r.aborted a.2 →
    r.credit s * r.g x s a ≤ (if r.opens x then k else 1) * w x s a * r.credit a.2 * r.g' x s a
end Run

/-- **The product (Hölder's inequality along a run).** If the weight's moment of order `α > 1` under the second host is at
most `M` at a release and one elsewhere, then the first chance is at most `k^{Qa} M^{Qs/α}` times the second to the power
`1 - 1/α`. The program chooses each call after all earlier answers. -/
def Product : Prop := ∀ (r : Run) (k M : ℝ≥0∞) (w : (x : r.Q) → r.σ → r.R x × r.σ → ℝ≥0∞) (α : ℝ) (Qa Qs : ℕ),
  1 < α → 1 ≤ k → 1 ≤ M → r.Steps k w Qa Qs →
  (∀ x s, mean (r.g' x s) (fun a => w x s a ^ α) ≤ if r.releases x then M else 1) →
  r.first True ≤ k ^ Qa * (M ^ Qs) ^ α⁻¹ * r.second True ^ (1 - α⁻¹)

/-! ## The terms of the theorem -/

/-- The counts, figures and advantages in the theorem. -/
structure Terms where
  /-- `T` of `N`, with `m = N - T + 1`. -/
  (T m : ℕ)
  /-- Queries to oracles, attempts in pools, answered attempts and runs of the engine. -/
  (Qh Qa Qs Qrun : ℕ)
  /-- The prime of the scores. -/
  P : ℕ
  /-- One over the chance that a deal passes the key check. -/
  R : ℝ
  /-- `Z`, one plus a bound on the mean mass of the lack. -/
  Z : ℝ
  /-- The comb's ripple `ε` at `D₀`. -/
  ε : ℝ
  /-- `Λ_grid`. -/
  gridLoss : ℝ
  /-- The order `α'`. -/
  α : ℝ
  /-- Advantages: the PRF, the engine's three lattice problems, grid MLWE and SelfTargetMSIS. -/
  (prf mlwe₆ rlwe mlwe₃₈ grid st : ℝ)

namespace Terms
variable (t : Terms)

/-- `2^{-x}`. -/
def bits (x : ℝ) : ℝ := (2 : ℝ) ^ (-x)
/-- `h_max = min(T, m)`. -/
def hmax : ℕ := min t.T t.m
/-- The smoothing factor `e_s`. -/
def es : ℝ := (1 + bits 110) / (1 - bits 110)
/-- `η`. -/
def η : ℝ := exp (t.Qrun * bits 75.78)
/-- `ε_once`. -/
def once : ℝ := 3 * (t.Qh : ℝ) ^ 2 * bits 513
/-- `ε_run`. -/
def run : ℝ := t.Qh * bits 248
/-- `Chan`. -/
def chan : ℝ := 2 * t.prf + (t.Qrun : ℝ) ^ 2 * bits 256 + (t.Qh : ℝ) ^ 2 * bits 512 + t.Qrun * t.Qh * bits 508
/-- `Pair`. -/
def pair : ℝ := t.prf + (t.m.choose 2 : ℝ) * t.Qh * bits 256 + t.Qrun * bits 249
/-- `Trap`. -/
def trap : ℝ := 32 * (t.T - 1) * t.mlwe₆ + bits 293
/-- `Eng`. -/
def eng : ℝ := 5 * t.rlwe + 2 * t.m * t.mlwe₃₈ + bits 300
/-- `Adv_MPC`. -/
def mpc : ℝ := t.chan + t.R * (t.pair + t.trap + t.Qrun * bits 130.7 + t.η * t.Qrun * t.eng)
/-- `ε_A`, at its bound. -/
def εA : ℝ := bits 218
/-- `ε₁`. -/
def ε₁ : ℝ := (t.hmax + 1) * t.Qh * bits 256
/-- `ε₂`. -/
def ε₂ : ℝ := t.Qa * es * (t.Qh + 64 * t.Qa) * bits 6000
/-- `ε_P`. -/
def εP : ℝ := t.Qh * bits 191.9 + 2 * (t.Qh : ℝ) ^ 2 * bits 384
/-- `ε_pre`. -/
def pre : ℝ := εA + t.ε₁ + t.εP + t.Qrun * (2 / (t.P : ℝ) ^ 3 + bits 169) + t.Qa * (1 / (t.P : ℝ) ^ 4 + t.T * bits 169.9)
/-- `ε_mid`. -/
def mid : ℝ := (t.hmax + 1) * t.ε₂ + t.Qa * (t.hmax * bits 165 + bits 212)
/-- `ε_post`. -/
def post : ℝ := t.Qa * bits 221 + bits 165
/-- `Λ_r`. -/
def rippleLoss : ℝ := t.Qs * releasePrice t.α t.ε t.hmax
/-- The factors in `ε_core`. -/
def factor : ℝ := t.Z ^ t.Qa * es ^ ((2 * t.T + 2) * t.Qa) * exp (t.rippleLoss + t.gridLoss)
/-- `ε_core`. -/
def core : ℝ := t.mid + t.factor * (t.grid + t.st + t.post) ^ (1 - 1 / t.α)
/-- `Λ_s` of Lemma 11, at `h = h_max`. -/
def samplerLoss : ℝ := t.Qa * t.hmax * bits 80.8 + t.Qa * (t.hmax.choose 2 : ℝ) * 1280 * bits 105.1 + bits 73.9
/-- What stands in the place of `ε_core` for samplers in fixed point. -/
def coreSampled : ℝ := t.Qa * t.hmax * bits 209 + exp t.samplerLoss * t.core ^ (1 - bits 14)
/-- The theorem's bound, with `x` in the place of `ε_core`. -/
def bound (x : ℝ) : ℝ := t.once + t.mpc + t.R * (t.run + t.η * t.pre + t.η * x)

/-- The ranges that the chain reads: `1 ≤ T`, `h_max ≤ 128`, a prime `P`, `Z ≥ 1`, `0 ≤ ε ≤ 2^{-40.5}`, `Λ_grid ≥ 0`,
`2 ≤ α' ≤ 2²⁸`, and no negative advantage under the power. The caps on the counts in `proofs/glaze.md` are read by its lemmas, and not by
the sum. -/
def InRange : Prop :=
  1 ≤ t.T ∧ t.hmax ≤ 128 ∧ t.P.Prime ∧ 1 ≤ t.Z ∧ 0 ≤ t.ε ∧ t.ε ≤ bits 40.5 ∧ 0 ≤ t.gridLoss ∧ 2 ≤ t.α ∧ t.α ≤ 2 ^ 28 ∧
  0 ≤ t.grid ∧ 0 ≤ t.st
end Terms

/-! ## The hops -/

/-- The chance of a win with no abort. -/
def win (G : PMF Prop) : ℝ := (G True).toReal

/-- In `G` the dealer deals until the key passes. In `G'` it deals once, and the game aborts unless the key passes. A key
passes with chance `1/R`. -/
def Dealt (R : ℝ) (G G' : PMF Prop) : Prop := ∃ (Key : Type) (deal : PMF Key) (pass : Key → Prop) (play : Key → PMF Prop),
  (deal.toOuterMeasure {k | pass k}).toReal * R = 1 ∧ G = (given deal pass).bind play ∧
  G' = deal.bind fun k => if pass k then play k else .pure False

/-- Both games run one program against the tosses of all pools, over a field of `P` elements and for at most `Qa`
attempts, and `G'` aborts if a toss has fitted a false sum. -/
def Tossed (P Qa : ℕ) (G G' : PMF Prop) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Fintype F) (A : Prog (List (Listed F)) (fun _ => Fin 4 → F) Prop),
    Fintype.card F = P ∧ Attempts A Qa ∧ G = (lawWith (tosses F) A False).map Prod.fst ∧
    G' = (lawWith (tosses F) A False).map fun a => a.1 ∧ ¬ a.2

/-- Both games run one program, `G` against pairwise masks and `G'` against their simulator. -/
def Masking (G G' : PMF Prop) : Prop :=
  ∃ (N : ℕ) (L Γ : Type) (_ : Fintype L) (_ : AddCommGroup Γ) (_ : Fintype Γ) (H : L → Finset (Fin N))
    (A : Prog (Request N L Γ) (fun _ => Option Γ) Prop), G = (masked H).law A ∧ G' = (simulated H).law A

/-- Game 7 and the first half of Game 8, as Lemmas 9 (a) and 5 (c) compare them. An attempt costs the factor `Z e_s^T`, and
a release the weight `Ξ (1 + τ̄)`, where `Ξ` and `τ̄` meet the bounds of Lemma 5 (c) under the draw of the second game. -/
def Tilted (t : Terms) (G G' : PMF Prop) : Prop :=
  ∃ (r : Run) (Ξ τ : (x : r.Q) → r.σ → r.R x × r.σ → ℝ), G = r.first ∧ G' = r.second ∧
    r.Steps (.ofReal (t.Z * Terms.es ^ t.T))
      (fun x s a => if r.releases x then .ofReal (Ξ x s a * (1 + τ x s a)) else 1) t.Qa t.Qs ∧
    ∀ x s, r.releases x →
      mean (r.g' x s) (fun a => .ofReal (Ξ x s a)) = 1 ∧ (∀ a, |Ξ x s a - 1| ≤ 2.01 * t.ε) ∧
      mean (r.g' x s) (fun a => .ofReal ((Ξ x s a - 1) ^ 2)) ≤ .ofReal (1.001 * t.ε ^ 2) ∧
      (∀ a, 0 ≤ τ x s a ∧ τ x s a ≤ t.hmax * Terms.bits 67.8) ∧
      mean (r.g' x s) (fun a => .ofReal (τ x s a)) ≤ .ofReal (2.5 * t.hmax * Terms.bits 77)

/-- The two halves of Game 8, as Lemma 9 (c) compares them: an attempt costs the factor `e_s^{T + 2}`. -/
def Scaled (t : Terms) (G G' : PMF Prop) : Prop :=
  ∃ r : Run, G = r.first ∧ G' = r.second ∧ r.Steps (.ofReal (Terms.es ^ (t.T + 2))) (fun _ _ _ => 1) t.Qa t.Qs

/-- The games, in their order. A primed game is a step inside the game of that number in `proofs/glaze.md`. -/
structure Games where
  (real one once two three four four' five five' six seven tilted eight capped mapped nine : PMF Prop)

/-- The hops before and after the samplers, each with the lemma that proves it, as in Table 2 of `proofs/glaze.md`. -/
structure Hops (t : Terms) (G : Games) : Prop where
  /-- Game 1: collisions, late preimages, fresh coins and ideal commitments (Rime's Lemmas 2 and 4; Lemmas 7 and F). -/
  collisions : win G.real ≤ t.once + t.chan + win G.one
  /-- Game 2, first step: one deal. -/
  deal : Dealt t.R G.one G.once
  /-- Game 2: hidden seeds, ideal pair keys and trapdoors (Lemma F). -/
  keys : win G.once ≤ t.run + t.pair + t.trap + win G.two
  /-- Game 3: the engine's functionality (Lemmas L, U, C and 6). -/
  engine : win G.two ≤ t.Qrun * Terms.bits 130.7 + t.η * (win G.three + t.Qrun * t.eng)
  /-- Game 4: the matrix smooths (Rime's Lemma 3). -/
  matrix : win G.three ≤ Terms.εA + win G.four
  /-- Game 5 but for false totals: unsent secrets, ideal proofs, views, links, long entries and rotations (Lemmas 4 (a),
  P, R and 8). -/
  proofs : win G.four ≤ t.ε₁ + t.εP + t.Qrun * (2 / (t.P : ℝ) ^ 3 + Terms.bits 169) + t.Qa * (t.T * Terms.bits 169.9) +
    win G.four'
  /-- Game 5: false totals (Lemma 4 (b)). -/
  totals : Tossed t.P t.Qa G.four' G.five
  /-- Game 6: uniform answers short of a release (Rime's Lemma 5). -/
  masks : Masking G.five' G.six
  /-- Game 7: fresh inputs, failed honest proofs, large totals and roundings (Rime's Lemma 6; Lemma 8 (d)). -/
  fresh : win G.six ≤ t.mid + win G.seven
  /-- Game 8, first half (Lemmas 5 and 9 (a), (b)). -/
  tilt : Tilted t G.seven G.tilted
  /-- Game 8, second half (Lemma 9 (c)). -/
  simulate : Scaled t G.tilted G.eight
  /-- Caps on the loops (Lemma 9 (d)). The aborts that no reduction can test are dropped here. -/
  caps : win G.eight ≤ t.Qa * Terms.bits 221 + Terms.bits 165.5 + win G.capped
  /-- Game 9, first step: the map from the grid (Lemma K; Lemmas E2 and E3 on estimates). -/
  map : win G.capped ≤ exp t.gridLoss * win G.mapped
  /-- Game 9: grid MLWE, with the error of the map. -/
  mlwe : win G.mapped ≤ t.grid + Terms.bits 304 + win G.nine
  /-- The end: SelfTargetMSIS (Rime's Lemma 12 (a)). -/
  solve : win G.nine ≤ t.st

/-- **The theorem's sum.** In the exact model, drawing latents and nonces late changes nothing (Rime's Lemma 4), and the
hops give the bound with `ε_core`. -/
def Chain : Prop := ∀ (t : Terms) (G : Games), t.InRange → Hops t G → win G.five ≤ win G.five' →
  win G.real ≤ t.bound t.core

/-- **Corollary 1's sum.** With samplers in fixed point, Lemma 11 (a) takes the place of that step. -/
def ChainSampled : Prop := ∀ (t : Terms) (G : Games), t.InRange → Hops t G →
  win G.five ≤ t.Qa * t.hmax * Terms.bits 209 + exp t.samplerLoss * win G.five' ^ (1 - Terms.bits 14) →
  win G.real ≤ t.bound t.coreSampled

/-! ## Reading the bound -/

/-- The rows of Table 3 of `proofs/glaze.md` and the caps on the counts: `T ≤ 20`, `h_max ≤ 7`, `Q_a ≤ 2⁷²`, `Q_s, Q_run ≤ 2⁶⁴`,
`Q_h ≤ 2¹⁸⁰`, the prime `P = 240 q 2¹³ + 1`, the order `α' = 5,975`, and the computed figures `Q_a (Z - 1) ≤ 0.274`,
`ε ≤ 2^{-40.5}` and `Λ_grid ≤ 2⁻¹⁶`. -/
def Terms.OnRows (t : Terms) : Prop :=
  t.T ≤ 20 ∧ t.hmax ≤ 7 ∧ t.Qa ≤ 2 ^ 72 ∧ t.Qs ≤ 2 ^ 64 ∧ t.Qrun ≤ 2 ^ 64 ∧ t.Qh ≤ 2 ^ 180 ∧
  t.P = 240 * 8380417 * 2 ^ 13 + 1 ∧ t.α = 5975 ∧ 1 ≤ t.Z ∧ t.Qa * (t.Z - 1) ≤ 0.274 ∧ 0 ≤ t.ε ∧ t.ε ≤ Terms.bits 40.5 ∧
  t.gridLoss ≤ Terms.bits 16

/-- **The loss.** On the rows, at a value `x ≥ 2⁻¹⁹²` under the power, the factors and the power in `ε_core` cost at most 0.465
bit. The samplers have `Λ_s ≤ 0.016`, and cost at most 0.035 bit more at such a value. In the first inequality `x` stands for
the sum of the advantages against grid MLWE and SelfTargetMSIS and of `ε_post`, and in the second for `ε_core`. So the loss
is read against `x` and not against the advantages: `ε_post` is at least `2⁻¹⁶⁵`, and about `2⁻¹⁴⁹` at the caps, and `ε_mid`
reaches about `2⁻⁹⁰` there. It prices these two problems only. The engine's problems carry the factors in `Eng` and `Trap` and
the count of runs, and the additive terms are those of `SmallTerms` and `NoAdvantage`. -/
def Loss : Prop := ∀ t : Terms, t.OnRows → t.samplerLoss ≤ 0.016 ∧ ∀ x : ℝ, Terms.bits 192 ≤ x →
  t.factor * x ^ (1 - 1 / t.α) ≤ (2 : ℝ) ^ (0.465 : ℝ) * x ∧
  exp t.samplerLoss * x ^ (1 - Terms.bits 14) ≤ (2 : ℝ) ^ (0.035 : ℝ) * x

/-- **The small terms.** On the rows `η < 1.0003`, the statistical terms that grow with `Q_a` sum to at most `2⁻⁹⁰`, and the
engine's statistical term and the check of the links add at most `2^{-129.7}` for each run. -/
def SmallTerms : Prop := ∀ t : Terms, t.OnRows → t.η < 1.0003 ∧
  t.mid + t.post + t.Qa * (1 / (t.P : ℝ) ^ 4 + t.T * Terms.bits 169.9) ≤ Terms.bits 90 ∧
  Terms.bits 130.7 + t.η * (2 / (t.P : ℝ) ^ 3 + Terms.bits 169) ≤ Terms.bits 129.7

/-- **The whole bound with no advantage.** On the rows, with `m ≤ 7`, `R ≤ 1.03` and all six advantages zero, the bound is at
most `2⁻⁶³` at `Q_h ≤ 2¹²⁸`, where the guess of a salt in `ε_P` leads, and at most `2^{-65.5}` at `Q_h ≤ 2⁶⁴`, where the engine
and the check of the links lead. The term `ε_P` grows with `Q_h`, and is about `2⁻¹²` at the cap `2¹⁸⁰`. -/
def NoAdvantage : Prop := ∀ t : Terms, t.OnRows → t.m ≤ 7 → 0 ≤ t.R → t.R ≤ 1.03 → t.prf = 0 → t.mlwe₆ = 0 → t.rlwe = 0 →
  t.mlwe₃₈ = 0 → t.grid = 0 → t.st = 0 →
  (t.Qh ≤ 2 ^ 128 → t.bound t.core ≤ Terms.bits 63) ∧ (t.Qh ≤ 2 ^ 64 → t.bound t.core ≤ Terms.bits 65.5)

end Glaze
