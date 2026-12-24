import Mathlib
import Common.Prog
import Common.Dist

/-!
# The link between the two moduli in proofs/moulin-two-rounds.md, and the tail of honest sums

Each switched value `k` of a batch is held twice: as a uniform mask `V̂_k` modulo the prime `P` of the test, and as the
rounded value `m_k` modulo `M`, a product of small primes coprime to `P`. The link checks that the two agree, in the sense
that the integer `e*_k` with residues `-M V̂_k` modulo `P` and `P m_k` modulo `M`, taken in `(-PM/2, PM/2]`, is small. Honest
speakers round locally (step P2 of the design in that file), so their part of `e*_k` is a sum of rounding errors below `P` in size.

* **The Chinese remainder step** (`lift`) gives the integer of that range with two given residues.
* **The test** (`opened`, `coins`, `tail`). In each of `R` repetitions a coin `χ_t ∈ {0,1}^n` picks a subset sum of the switched values, and
  the sum is opened, under a mask `y_t`, as a residue modulo `P` and one modulo `M`. In the design a repetition passes if the lift of the
  opened pair is at most `β = (f + 1)(W_y - V_y)` in size. At most `R₀` repetitions may be
  refused, after the coins are seen. The coins are uniform on a nonempty set `S`.
* **The design's coins.** For `n ≥ 1,000` the design draws each coin uniformly among those of weight
  at most `w = ⌊0.55 n⌋`, and below it among all coins (`w = n`).
* **An honest speaker's refusals** (`part`). A speaker with sum `s`, `|s| ≤ V_y`, draws `y` uniform on `[-W_y, W_y]`,
  refuses unless `|s + y| ≤ W_y - V_y`, and otherwise sends `s + y`.
* **Honest sums are small** (`RoundingTail`). A rounding error of step P2 has mean 0 and takes two values `P` apart, so a
  subset sum of `w` of them exceeds `τ` in size with chance at most `2 exp(-2 τ²/(w P²))` (Hoeffding's inequality). At
  `w ≤ 0.55 n` and `τ = P √(0.55 n · 135 ln 2 / 2)` this is at most `2^-134`, by hand, and so it is for coins of any weight,
  where `V_y` takes `n` in place of `0.55 n`, at `w ≤ n` and `τ = P √(n · 135 ln 2 / 2)`. The errors here are `e - U'`: the offsets `U'` add at most
  `32M` to a sum, one value of each of the 32 attempts having one, which the term `32M` of `V_y` covers.

**The numbers.** The design takes `R = 768` and `R₀ = 204`. A batch of `K` attempts has `n = 384 K` switched
values. The term `32M` of `V_y` stops at batches of 32 attempts. The one claim of this file is `RoundingTail`. No claim here bounds the chance that a false link
passes or gives the law of what an honest speaker sends, as Lemma 1 of proofs/moulin-two-rounds.md does.
*Left out:* the dealing of `χ`, the echoes, the sharing of `y_t` and the test of fit, which the batch of the design
idealizes.
-/

noncomputable section
namespace TwoRound
open Classical Finset Common
open scoped ENNReal

/-! ## The Chinese remainder step -/

/-- The integer of `(-PM/2, PM/2]` with residue `a` modulo `P` and `b` modulo `M`. -/
def lift (P M : ℕ) (h : Nat.Coprime P M) (a : ZMod P) (b : ZMod M) : ℤ :=
  ((ZMod.chineseRemainder h).symm (a, b)).valMinAbs

/-! ## The test -/

/-- The pair that a repetition opens on the coin `χ`: `⟨χ, -M V̂⟩ + y` modulo `P` and `⟨χ, P m⟩ + y'` modulo `M`, where
`(y, y')` are the residues of its mask. -/
def opened {n : ℕ} (P M : ℕ) (Vh : Fin n → ZMod P) (m : Fin n → ZMod M) (y : ZMod P × ZMod M) (χ : Fin n → Bool) :
    ZMod P × ZMod M :=
  (∑ k, (if χ k then -(M : ZMod P) * Vh k else 0) + y.1, ∑ k, (if χ k then (P : ZMod M) * m k else 0) + y.2)

/-- `R` coins drawn independently and uniformly from `S` (uniform on `S^R`). -/
def coins {n : ℕ} (R : ℕ) (S : Finset (Fin n → Bool)) (hS : S.Nonempty) : PMF (Fin R → Fin n → Bool) :=
  PMF.uniformOfFinset (Fintype.piFinset fun _ : Fin R => S) (Fintype.piFinset_nonempty.2 fun _ => hS)

/-- The chance that at least `R - R₀` of `R` independent trials succeed, each with chance `p`. -/
def tail (R R₀ : ℕ) (p : ℝ) : ℝ := ∑ i ∈ Icc (R - R₀) R, (R.choose i : ℝ) * p ^ i * (1 - p) ^ (R - i)

/-! The design takes for `S` the coins of weight at most `w`. -/

/-! ## Honest speakers -/

/-- What an honest speaker with sum `s` sends for one repetition: `none` for a refusal, else `some (s + y)`, for `y` uniform on
`[-W, W]`. It refuses unless `|s + y| ≤ W - V`. -/
def part (W V : ℕ) (s : ℤ) : PMF (Option ℤ) :=
  (interval (-(W : ℤ)) (2 * W)).map fun y => if |s + y| ≤ (W : ℤ) - V then some (s + y) else none

/-- The rounding error of step P2 on a value `â` of `[0, P)` with the speaker's offset `U'` and coin `U`:
`e - U' = ⌊(â M + U + U')/P⌋ P - â M - U'`. It is `-φ` or `P - φ` for `φ = (â M + U') mod P`, with mean 0 over `U`. -/
def roundErr (P M a u' U : ℕ) : ℤ := ((a * M + U + u') / P : ℕ) * (P : ℤ) - a * M - u'

/-- **Honest sums are small.** For any values `â` and offsets `U'`, and coins `U` uniform on `[0, P)`, the sum of the rounding
errors that a coin `χ` of weight `w` picks exceeds `τ > 0` in size with chance at most `2 exp(-2 τ²/(w P²))`. -/
def RoundingTail : Prop := ∀ (P M n : ℕ) [NeZero P] (a : Fin n → Fin P) (u' : Fin n → Fin M) (χ : Fin n → Bool) (τ : ℝ), 0 < τ →
  ((unif (Fin n → Fin P)).toOuterMeasure
    {U | τ < |∑ k, if χ k then (roundErr P M (a k) (u' k) (U k) : ℝ) else 0|}).toReal ≤
    2 * Real.exp (-2 * τ ^ 2 / ((univ.filter fun k => χ k).card * (P : ℝ) ^ 2))

end TwoRound
