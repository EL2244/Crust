import ExactSeeds.Proof.Plan
import LowerBounds.Exact.Proof.Step
import Common.Tools.Law
/-! # A guess of an answer that was not released: the step for one message -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Common ExactSeeds.Online
open Finset hiding image
open LowerBounds.Exact (law fixedHash Plain)
open scoped BigOperators ENNReal

/-- The plan that a simulated attempt draws at its message. -/
def planLaw (H : Bytes → Out) (S : Setting) (L : ℕ) (a : Rho × Mat) (t : Vec 6 Fq) (signer : Bytes → Plain (Option Sig))
    (msg : Bytes) : PMF Plan := (law ((simulated (fixedHash H) S L a t signer).top .blank msg)).map Prod.snd
/-- A plan with a signature shows no leak, and `B w₁` bounds the chance of the high bits `w₁` together with a right guess of the
signature after the low part has opened under any named summands. -/
def Hides (S : Setting) (t : Vec 6 Fq) (ν : PMF Plan) (B : Tops → ℝ≥0∞) : Prop :=
  (∀ p ∈ ν.support, p.sig ≠ none → p.low = none ∧ p.nonce = none) ∧
  ∀ (w1 : Tops) (named : Vec 6 ℤ), (∀ k, 0 ≤ named k ∧ named k ≤ S.f * 1023) →
    ∀ g : Vec 6 ℤ × Option Band → Sig → ℝ≥0∞, (∀ v, ∑' σ, g v σ ≤ 1) →
      mean ν (fun p => ind (p.w1 = w1) * p.sig.elim 0 fun σ =>
        mean (law (opening S t p.w1 p.c p.u true named)) fun v => g v σ) ≤ B w1
/-- From one message to whole runs: each attempt adds at most the sum of the bounds. -/
def GuessRun : Prop := ∀ (H : Bytes → Out) (S : Setting) (L : ℕ) (a : Rho × Mat) (t : Vec 6 Fq)
    (signer : Bytes → Plain (Option Sig)) (ε : ℝ≥0∞) (N : ℕ) (P : Driver (Bytes × Sig)),
  (∀ msg, ∃ B, Hides S t (planLaw H S L a t signer msg) B ∧ ∑ w1, B w1 ≤ ε) → P.Starts N →
  (run S (simulated (fixedHash H) S L a t signer) P).toOuterMeasure {r | Guessed r} ≤ N * ε
end ExactSeeds.Proof
