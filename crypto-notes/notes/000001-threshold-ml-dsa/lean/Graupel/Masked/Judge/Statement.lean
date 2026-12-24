import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Independence.Basic
/-! # Graupel with masked points: what a judge of noise can see

Three parts. The first follows `proofs/graupel-masked.md`, the second counts the cheaters that escape a judge, and the third bounds the misses of looks with
coins, as defined below. All noise is normal on the
real line, as in that file. No hash,
lattice, message, name, certificate or game appears.

* **Theorem 1.** `ClaimLooks` is its first bound and `ClaimDraw` its last. `ClaimInverse` ties `tailInv` to the tail, and
  `ClaimNever` is the case `ε = 0`. `ClaimSharp` is stated below its proof: the term `1/σ_x²` may be divided by four.
* **The table.** `ClaimTable` gives five rows as arithmetic on the rules below, with rows 1 to 4 as in Table 1 of that file and row 5 for looks with coins. `ClaimLeast` reads rows 1 to 3 on
  judges, for one kind of cheater.
* **Misses.** `ClaimStep` is the step on values, `ClaimShare` the sum over places and signs, and `ClaimRow` the figures at six sizes.

**The model of Theorem 1.** The code of a dispute is any Markov kernel from the dither at one coefficient to a view, so it may use
further private coins. It reads nothing of the nonce, which is the premise on independence in that theorem. The response at this
coefficient is dither plus nonce. The rest of the response is handed to the judge and left out of the sum: the product of challenge
and key, the dithers and shifts of the other signers, and place and sign of the spike. "A normal part stays hidden" is read as in the
proof of Theorem 1 in `proofs/graupel-masked.md`: the dither less a function of the view is normal, of one variance at all views, and independent of the view. A view
with a bit coin, a decline, a rounding or a reduction fails this as it stands.

**How to read the table.** The entries are ceilings on what a judge can bear: this many cheaters are enough. In rows 1 to 3 an entry is
the least `f` at which `f` times the chance of a strike is at most one half, for cheaters that add equal shares of one spike to honest
draws and run the honest code, with honest coins, on the sum. A larger product does not show a strike of the group with chance over
one half, and nothing is said of larger `f`. Other cheaters can escape earlier, as two controls show. Rows 4 and 5 count a fit
under a bound, so they do not compare with rows 1 to 3. Row 5 counts the room under a sign coin. At `n_h = 1`, where the protocol never
signs, its rule on coins can give a bit coin, and four cheaters among five signers pass beside each honest part from -80,000 on,
which is 82% of attempts (computed), where row 5 has 7.

**The model of misses.** The measure stands for the law of a good attempt. That the honest part of each coefficient is normal of
deviation `σ_h` under it is a premise. Honest parts need not be independent, and the lies are any functions of the attempt. No claim
here ties a visible lie to a strike, and no count of cheaters appears here. The event also holds misses with no lie. The bound is void at 1,971 of the 5,292
sizes with `T + 2 ≤ N < 3T` and `N ≤ 128` (computed), first at 19 of 55, and `ClaimRow` is for all `N` signing: with one party out the
bound is over 86% at 67 of 100. Bounds may be rounded down, and lists that round up lie outside.

**What lies outside.** Discrete draws and the sampler. Views that read the nonce, so looks that are chosen from the response, and
that a given dispute lies in the class of Theorem 1. Cheaters that pick their own coins, draw from another law or share
the spike unevenly. Other heights of the spike, and that this one spoils half of the good attempts. The ratio cost of cut draws and the
proof of range in row 4. Misses on the hints. -/
noncomputable section
namespace Graupel.Masked.Judge
open MeasureTheory ProbabilityTheory Set

/-- The normal distribution of mean `μ` and deviation `s`. -/
def normal (μ s : ℝ) : Measure ℝ := gaussianReal μ (NNReal.mk (s ^ 2) (sq_nonneg s))

/-- The normal tail: the chance that a standard normal value exceeds `x`. -/
def tail (x : ℝ) : ℝ := (normal 0 1).real (Ioi x)

/-- The inverse of the tail. -/
def tailInv (ε : ℝ) : ℝ := sInf {x | tail x ≤ ε}

/-- `tailInv` is the inverse of the tail on `(0, 1)`, and the tail falls strictly. -/
def ClaimInverse : Prop := StrictAnti tail ∧ ∀ ε, 0 < ε → ε < 1 → tail (tailInv ε) = ε

/-! ## Theorem 1 -/

/-- The code of a dispute with views in `V`, and a judge. -/
structure Test (V : Type) [MeasurableSpace V] where
  /-- The law of all that the code shows, given the dither on which it runs. -/
  shows : Kernel ℝ V
  markov : IsMarkovKernel shows
  /-- The chance of a strike, given the view and the response. -/
  strikes : V × ℝ → ℝ
  measurable : Measurable strikes
  nonneg : ∀ p, 0 ≤ strikes p
  le_one : ∀ p, strikes p ≤ 1

namespace Test

/-- A signer draws a dither of deviation `σi`, adds `a` and runs the code on the sum. This is the joint law of sum and view. An honest
signer has `a = 0`. -/
def shown {V : Type} [MeasurableSpace V] (J : Test V) (σi a : ℝ) : Measure (ℝ × V) :=
  ((normal 0 σi).map (· + a)).compProd J.shows

/-- The chance that this signer is struck, beside an independent nonce of deviation `σx`. -/
def struck {V : Type} [MeasurableSpace V] (J : Test V) (σi σx a : ℝ) : ℝ :=
  ∫ p, J.strikes (p.1.2, p.1.1 + p.2) ∂(J.shown σi a).prod (normal 0 σx)

/-- At an honest signer the view leaves a normal part of deviation `σ0` hidden. -/
def Hides {V : Type} [MeasurableSpace V] (J : Test V) (σi σ0 : ℝ) : Prop :=
  ∃ m : V → ℝ, Measurable m ∧ IndepFun (fun p => p.2) (fun p => p.1 - m p.2) (J.shown σi 0) ∧
    (J.shown σi 0).map (fun p => p.1 - m p.2) = normal 0 σ0

end Test

/-- The bound of Theorem 1 at the shift `|a| * √(n_h / 4σ² + c / σ_x²)`. The hidden part has a variance of `σ² / n_h` or more. -/
def Looks (c : ℝ) : Prop :=
  ∀ (V : Type) [MeasurableSpace V] (J : Test V) (σ σi σ0 σx a ε : ℝ) (nh : ℕ), 0 < σ → 0 < σx → 1 ≤ nh → 0 < ε → ε < 1 →
    J.Hides σi σ0 → σ ^ 2 / nh ≤ σ0 ^ 2 → J.struck σi σx 0 ≤ ε →
    J.struck σi σx a ≤ tail (tailInv ε - |a| * √(nh / (4 * σ ^ 2) + c / σx ^ 2))

/-- **Theorem 1, first claim.** -/
def ClaimLooks : Prop := Looks 1

/-- The same with a quarter of the term for the nonce. -/
def ClaimSharp : Prop := Looks (1 / 4)

/-- **Theorem 1, last claim.** No premise on what is hidden or on the width of the nonce. -/
def ClaimDraw : Prop :=
  ∀ (V : Type) [MeasurableSpace V] (J : Test V) (σ σi σx a ε : ℝ) (nh : ℕ), 0 < σ → 1 ≤ nh → 0 < ε → ε < 1 →
    σ ^ 2 / nh ≤ σi ^ 2 → J.struck σi σx 0 ≤ ε → J.struck σi σx a ≤ tail (tailInv ε - |a| * √nh / σ)

/-- A judge that never strikes an honest signer with a normal dither never strikes one that shifts it. -/
def ClaimNever : Prop :=
  ∀ (V : Type) [MeasurableSpace V] (J : Test V) (σi σx a : ℝ), σi ≠ 0 → J.struck σi σx 0 = 0 → J.struck σi σx a = 0

/-! ## The numbers on the response -/

/-- The modulus `q` of ML-DSA. -/
def q : ℝ := 8380417
/-- `γ₁ - β` of ML-DSA-65, the verifier's bound on a coefficient and the size of the spike. It is `66.44 σ`. -/
def edge : ℝ := 2 ^ 19 - 196
/-- Graupel's width `σ` of the dither on the first part of the nonce. -/
def sigma : ℝ := 7887.62
/-- The deviation `σ_x` of the nonce there. -/
def sigmaX : ℝ := 86354.6

/-- `n_h` for `V` signers at the threshold `T`. -/
def nH (T V : ℕ) : ℕ := V - T + 1
/-- `f_S`. -/
def fS (T V : ℕ) : ℕ := (V - T) / 2
/-- The variance `σ_t²` of thin noise. -/
def thin (T V : ℕ) : ℝ := 2.01 * sigma ^ 2 / nH T V
/-- The deviation `σ_h` of the honest part. -/
def honest (T V : ℕ) : ℝ := √(sigmaX ^ 2 + (V - fS T V : ℕ) * thin T V)
/-- The bound `ϑ` for a look on one place of the response. -/
def bound (T V : ℕ) (seen : ℝ) : ℝ := 5 * √(2 * thin T V) + thin T V / honest T V ^ 2 * min |seen| (7 * honest T V)
/-- The margin in the choice of the coin. -/
def margin (T V : ℕ) : ℝ := 7 * honest T V

/-! ## The table -/

/-- `F` is the least number from 1 on with the property `P`. -/
def Least (P : ℕ → Prop) (F : ℕ) : Prop := IsLeast {f | 1 ≤ f ∧ P f} F

/-- A row of the table: the least `f` with `P f n_h` at `n_h = 1`, `f + 1` and `2f + 1`. -/
def Row (P : ℕ → ℕ → Prop) (F₁ F₂ F₃ : ℕ) : Prop :=
  Least (fun f => P f 1) F₁ ∧ Least (fun f => P f (f + 1)) F₂ ∧ Least (fun f => P f (2 * f + 1)) F₃

/-- Rows 1 and 2: each of `f` cheaters adds `edge / f`, and `f` times the first bound of Theorem 1 is at most one half. -/
def LooksBound (ε : ℝ) (f nh : ℕ) : Prop :=
  f * tail (tailInv ε - edge / f * √(nh / (4 * sigma ^ 2) + 1 / sigmaX ^ 2)) ≤ 1 / 2

/-- Row 3: the same with the last bound of Theorem 1. -/
def DrawBound (ε : ℝ) (f nh : ℕ) : Prop := f * tail (tailInv ε - edge / f * √nh / sigma) ≤ 1 / 2

/-- Row 4: a share of the spike fits under 11 deviations of a draw of variance `σ² / n_h`. -/
def CutFits (f nh : ℕ) : Prop := edge / f ≤ 11 * (sigma / √nh)

/-- Row 5: a share of the spike fits under `bound`, read at the spike, for `T + n_h - 1` signers. This is the room under a
sign coin. The bound reads `T`, which the table does not name. Here `t f` is the threshold beside `f` cheaters. -/
def DisputeFits (t : ℕ → ℕ) (f nh : ℕ) : Prop := edge / f ≤ bound (t f) (t f + nh - 1) edge

/-- **The table, rows 1 to 5.** Row 5 holds for each choice of thresholds above `f`, up to `f + 512`. -/
def ClaimTable : Prop :=
  Row (LooksBound (2⁻¹ ^ 128)) 3 10 19 ∧ Row (LooksBound (2⁻¹ ^ 20)) 11 349 1031 ∧ Row (DrawBound (2⁻¹ ^ 128)) 6 39 80 ∧
    Row CutFits 7 38 74 ∧ ∀ t : ℕ → ℕ, (∀ f, f < t f ∧ t f ≤ f + 512) → Row (DisputeFits t) 7 44 87

/-- Each judge that leaves a variance of `σ² / n_h` or more hidden, and strikes an honest signer with chance at most `ε`, strikes one
that adds `edge / f` with chance at most `1 / 2f`. -/
def EscapesLooks (ε : ℝ) (f nh : ℕ) : Prop :=
  ∀ (V : Type) [MeasurableSpace V] (J : Test V) (σi σ0 : ℝ), J.Hides σi σ0 → sigma ^ 2 / nh ≤ σ0 ^ 2 →
    J.struck σi sigmaX 0 ≤ ε → f * J.struck σi sigmaX (edge / f) ≤ 1 / 2

/-- The same for each judge of a dither of variance `σ² / n_h` or more. -/
def EscapesDraw (ε : ℝ) (f nh : ℕ) : Prop :=
  ∀ (V : Type) [MeasurableSpace V] (J : Test V) (σi : ℝ), sigma ^ 2 / nh ≤ σi ^ 2 →
    J.struck σi sigmaX 0 ≤ ε → f * J.struck σi sigmaX (edge / f) ≤ 1 / 2

/-- **Rows 1 to 3 of the table, on judges,** against equal shares and honest code on the sum. At each smaller `f` some width of the dither
and some judge of the class give a product over one half, so the bounds of Theorem 1 lose no entry. -/
def ClaimLeast : Prop :=
  Row (EscapesLooks (2⁻¹ ^ 128)) 3 10 19 ∧ Row (EscapesLooks (2⁻¹ ^ 20)) 11 349 1031 ∧ Row (EscapesDraw (2⁻¹ ^ 128)) 6 39 80

/-! ## Misses -/

/-- The representative of `x` modulo `q` that is nearest to 0. -/
def centred (x : ℝ) : ℝ := x - q * round (x / q)

/-- The sign of a place, where 0 has the sign `+1`. -/
def signOf (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

/-- A lie along a look on one place is visible, under the coin that fits what is seen and a bound `θ`. A bit coin sees a lie over
`2 f_S θ` from 0, and a sign coin one over `f_S θ` from both 0 and `q / 2`. -/
def Visible (T V : ℕ) (θ seen lie : ℝ) : Prop :=
  if 2 * fS T V * θ + margin T V < |seen| then 2 * fS T V * θ < |centred lie|
  else fS T V * θ < |centred lie| ∧ fS T V * θ < |centred (lie - q / 2)|

/-- A place with the honest part `h` and the cheaters' part `lie` fails the verifier's bound, and the look at this place with its
sign shows no visible lie. -/
def Unseen (T V : ℕ) (θ h lie : ℝ) : Prop :=
  let z := centred (h + lie)
  edge ≤ |z| ∧ ¬Visible T V θ (signOf z * z) (signOf z * lie)

/-- The least size of an honest part at such a place: `γ₁ - β - f_S ϑ`, with `ϑ` read at `γ₁ - β`. -/
def reach (T V : ℕ) : ℝ := edge - fS T V * bound T V edge

/-- **The step on values.** It holds for `bound` and for each smaller one, as a table that rounds down gives. -/
def ClaimStep : Prop :=
  ∀ (T V : ℕ) (θ h lie : ℝ), 1 ≤ T → T ≤ V → V ≤ 128 → θ ≤ bound T V (centred (h + lie)) → Unseen T V θ h lie → reach T V ≤ |h|

/-- The bound on misses. -/
def share (T V : ℕ) : ℝ := 2560 * tail (reach T V / honest T V)

/-- **Misses.** The event asks for any place, so it holds the event for the place of largest size. -/
def ClaimShare : Prop :=
  ∀ (T V : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (θ h lie : Fin 1280 → Ω → ℝ),
    1 ≤ T → T ≤ V → V ≤ 128 → (∀ p, HasLaw (h p) (normal 0 (honest T V)) μ) →
    (∀ p ω, θ p ω ≤ bound T V (centred (h p ω + lie p ω))) →
    μ.real {ω | ∃ p, Unseen T V (θ p ω) (h p ω) (lie p ω)} ≤ share T V

/-- **The bound on misses,** in percent, with all `N` signing. The figures are rounded up, and the last bound is void. -/
def ClaimRow : Prop :=
  100 * share 3 5 ∈ Ioc 0.006 0.01 ∧ 100 * share 7 10 ∈ Ioc 0.005 0.01 ∧ 100 * share 13 25 ∈ Ioc 1.1 1.2 ∧
    100 * share 17 25 ∈ Ioc 0.31 0.32 ∧ 100 * share 67 100 ∈ Ioc 74 75 ∧ 100 < 100 * share 34 100

end Graupel.Masked.Judge
