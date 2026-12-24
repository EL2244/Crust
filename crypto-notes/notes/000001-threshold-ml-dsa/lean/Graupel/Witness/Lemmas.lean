import Graupel.Statement.Rejection
import Graupel.Statement.RejectionAbstract
import Graupel.Statement.Smudging
/-! # Graupel: witnesses and controls for the statements on rejection and smudging

The games can be played, and the hypotheses can be met at the real sizes. The bound for the real test fails if the
test always accepts, at the zero key and at a key other than zero, which the accept bit shows. The step that forgets
the centre fails if the rounding error is a fixed vector far from zero. The abstract bound fails for a shift with no
rejection, which the response shows. The smudging bound fails once its caps are raised, for one party whose ideal centre lies 1,000 away,
and at the real caps the box answers a request of full size at each step but the resharing.

The controls on rejection have three limits. Those on the real test read the accept bit alone, so they would pass if a
response did not move with `c s`: no control here shows, at a nonzero key and the real sizes, that a response that keeps
`c s` breaks the bound. `Reached` is shown at the zero key alone. The control on the abstract bound uses a shift of
`2 R + 20`, where `R` bounds the nonce on the attempt's first coordinate, far above the real shift `0.0611 ρ`. No
control on smudging uses narrower noise. -/
noncomputable section
namespace Graupel.Witness
open Classical Finset Common MeasureTheory
open scoped ENNReal

section
open Rejection
/-- A request for position `k` of block 0. -/
def request (c : Challenge) (k : Fin 7) : Request := ⟨0, k, c, (7884, 1314), 0⟩
/-- The accept bit of an answered request. -/
def bit (r : Option Outcome) : Option Bool := r.map (·.2.isSome)
/-- One block and two requests. The adversary wins if both show the bit `b`. -/
def twice (c : Challenge) (b : Bool) : Prog Call Call.Reply Bool := .ask (.inl 0) fun _ => .ask (.inr (request c 0)) fun r =>
  if bit r = some b then .ask (.inr (request c 1)) fun r' => .ret (bit r' == some b) else .ret false
/-- The real test can accept twice on one block, and it can reject twice. It is shown at the zero key. -/
def Reached : Prop := ∃ s ∈ testedKey.support, ∃ Γ ∈ (roundedGamma (gammaCentre s)).support, ∃ c, ∀ b,
  0 < (attempts 1 2 (real s Γ)).chance fun _ => twice c b
/-- The real attempt with a test that always accepts. -/
def alwaysAccept (s : Pair) (Γ : Gamma) : Answer := fun b k c dev u =>
  outcome (rejectionTest b k c s Γ).1 true dev (scaledNonce (nonce b k) + challengeTimes c s - u)
/-- Control: no simulation at rates up to 0.5675 meets the bound for that test. It is shown at the zero key, with one
attempt, from the accept bit. -/
def OpenTestFails : Prop := ∀ P₀ g, (∀ v, g v ≤ 0.5675) →
  ∃ s ∈ testedKey.support, ∃ Γ ∈ (roundedGamma (gammaCentre s)).support, ∃ B,
    2 ^ (0.115 : ℝ) * (attempts 1 1 (simulated P₀ g fun k => Γ k - gammaCentre s k)).chance B ^ (449 / 450 : ℝ) +
      2 ^ (-136.7 : ℝ) < (attempts 1 1 (alwaysAccept s Γ)).chance B
/-- Control at a nonzero key: the bound for a test that always accepts also fails at a tested key other than zero, where
the rounding error of `Γ` moves the simulated rate by a factor of at most `exp (1 / 1000)`. Like `OpenTestFails`, it reads
the accept bit alone, with one attempt. -/
def OpenTestFailsAtKey : Prop := ∀ P₀ g, (∀ v, g v ≤ 0.5675) →
  ∃ s ∈ testedKey.support, s ≠ 0 ∧ ∃ Γ ∈ (roundedGamma (gammaCentre s)).support, ∃ B,
    2 ^ (0.115 : ℝ) * (attempts 1 1 (simulated P₀ g fun k => Γ k - gammaCentre s k)).chance B ^ (449 / 450 : ℝ) +
      2 ^ (-136.7 : ℝ) < (attempts 1 1 (alwaysAccept s Γ)).chance B
/-- Control on `ForgetsCentre`: if the rounding error were a fixed vector far from zero, the bit would accept at each
call, and the bound against the Gaussian vector would fail after one call, for rates between 0.455 and 0.5675. It reads
the accept bit alone. -/
def FixedErrorFails : Prop := ∀ P₀ g, (∀ v, 0.455 ≤ g v ∧ g v ≤ 0.5675) → ∃ ρ B, ∀ bits,
  2 ^ (0.0001 : ℝ) * (flags P₀ g (gridGaussian bits) 1).chance B < (flags P₀ g (PMF.pure ρ) 1).chance B
end

section
open Rejection.Abstract
/-- A block of the real size, with seven attempts, has fair tests with shifts of norm `0.0611 ρ`. The tests are made for
this witness and are not Graupel's own test. -/
def FairTests : Prop := ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (Y : Layout ι (Fin 7)) (U : Matrix ι ι ℝ) (σ : Signs ι)
  (A : Tests Y Unit Bool (Hidden ι)), Fintype.card ι = 20480 ∧ Flat U ∧ NearUniform σ ∧
    (∀ j, normSq (A.v j ()) = (0.0611 * rho) ^ 2) ∧ Fair (source U σ) A
/-- Control: the label and the bit have their public distributions, whatever the nonce, so nothing hides the shift. Then
the bound fails after one use. The shift is not bounded here, and the proof takes one far above the real `0.0611 ρ`. -/
def ShiftIsSeen : Prop := ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (Y : Layout ι (Fin 7)) (U : Matrix ι ι ℝ)
  (σ : Signs ι) (A : Tests Y Unit Bool (Hidden ι)), Fintype.card ι = 20480 ∧ Flat U ∧ NearUniform σ ∧
    A.pa = A.simulated.pa ∧ A.pr = A.simulated.pr ∧
    ∃ (ch : ∀ t, Past Unit Bool ι t → Move Unit (Fin 7) Unit) (hch : ∀ t, Measurable (ch t)) (E : Set (Past Unit Bool ι 1)),
      Legal ch ∧ (∀ h, #(used ch 1 h) ≤ 1) ∧ MeasurableSet E ∧
      .ofReal (2 ^ (0.115 : ℝ)) * process (source U σ) rho A.simulated (.dirac ()) ch hch 1 E ^ (449 / 450 : ℝ) +
        .ofReal (2 ^ (-136.7 : ℝ)) < process (source U σ) rho A (.dirac ()) ch hch 1 E
end

/-- Each step has a request of full size that fits, with each integer at distance 2 from its centre and the shift at its
cap. -/
def SmudgingRuns : Prop := ∀ (k : SmudgeStep) (T : ℕ), 1 ≤ T → ∃ x : SumRequest tableSampler,
  x.step = k ∧ x.n = k.size T ∧ x.η = k.parties T ∧ (∀ i j, (x.input i j).1 = (0, 2)) ∧
    ∑ i, x.shift i ^ 2 = SmudgeStep.cap T k ∧ x.Fits (SmudgeStep.cap T) T
/-- A request of one party at the value step. The party's centre and its integer are 0, and the centre of the ideal draw
is 1,000, so that the request's shift is 1,000. -/
def farRequest : SumRequest tableSampler := ⟨.value, 1, 1, fun _ _ => ⟨(0, 0), by norm_num⟩, fun _ => 1000⟩
/-- A program that makes this request once. It returns true if the box answers and each sum is at most 500. -/
def farProgram : Prog (Empty ⊕ SumRequest tableSampler) (SmudgeReply tableSampler fun e : Empty => e.elim) Bool :=
  .ask (.inr farRequest) fun r => .ret ((r : Option farRequest.Value).elim false fun v => decide (∀ i, (v i).2 ≤ 500))
/-- Control: the bound of `Smudging` needs its caps. With every cap raised to `2 ^ 20`, the box answers that request, and
the bound fails at the order 2 for the test that reads the program's answer. The party's noise is less than `2 ^ 59.9` in
size, so its rounded value is at most 32 and the real side is 1. The ideal draw, of width about 2 around 1,000, falls
below 500 with a chance under `e ^ -29000`, so the ideal side is below 1. -/
def CapsNeeded : Prop :=
  (ENNReal.ofReal 1.048 * Hop.val (smudgeBox (fun _ => 2 ^ 20) 1 0 (fun x => x.elim) (SumRequest.ideal 1024))
      (fun b _ => if b then 1 else 0) farProgram ((), 0)) ^ (1 - 1 / 2 : ℝ) <
    Hop.val (smudgeBox (fun _ => 2 ^ 20) 1 0 (fun x => x.elim) SumRequest.real) (fun b _ => if b then 1 else 0)
      farProgram ((), 0)
/-- At the real caps and for any number `T ≥ 1` of signers, the box answers a request of full size at each step but the
resharing: a program that makes the request once is answered with certainty. The box refuses every request at the
resharing step, since the claim allows no resharing. -/
def SmudgingAnswers : Prop := ∀ (k : SmudgeStep) (T : ℕ), 1 ≤ T → (k ≠ .reshare → ∃ x : SumRequest tableSampler,
    x.step = k ∧ x.n = k.size T ∧ x.Fits (SmudgeStep.cap T) T ∧
    Hop.val (smudgeBox (SmudgeStep.cap T) T 0 (fun x => x.elim) SumRequest.real) (fun b _ => if b then 1 else 0)
      (.ask (.inr x) fun r => .ret (r : Option x.Value).isSome :
        Prog (Empty ⊕ SumRequest tableSampler) (SmudgeReply tableSampler fun e : Empty => e.elim) Bool) ((), 0) = 1) ∧
  (k = .reshare → ∀ (x : SumRequest tableSampler) (c : SmudgeStep → ℕ), x.step = k →
    smudgeBox (SmudgeStep.cap T) T 0 (fun x => x.elim) (R := fun e : Empty => e.elim) (σ := Unit) SumRequest.real (.inr x)
      ((), c) = .pure (none, (), c))
end Graupel.Witness
