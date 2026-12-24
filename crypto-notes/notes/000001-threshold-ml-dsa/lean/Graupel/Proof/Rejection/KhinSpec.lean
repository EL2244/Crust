import Graupel.Proof.Rejection.Defs
open Graupel.Rejection.Abstract

open Matrix Finset
open scoped Nat

namespace Mldsa.LawG.Khin

variable (ι : Type) [Fintype ι] [DecidableEq ι]

def OpnLeOne : Prop :=
  ∀ (U : Matrix ι ι ℝ), Flat U → ∀ (S : Finset ι) (η : ι → Bool), opn (WS U S η) ≤ 1

def BetaLeOne : Prop :=
  ∀ (U : Matrix ι ι ℝ), Flat U → ∀ (S : Finset ι) (K : ℕ), betaS U S K ≤ 1

def BetaAnti : Prop :=
  ∀ (U : Matrix ι ι ℝ), Flat U → ∀ (S : Finset ι) (K K' : ℕ), K ≤ K' → betaS U S K' ≤ betaS U S K

def Khintchine : Prop :=
  ∀ (U : Matrix ι ι ℝ), Flat U → ∀ (S : Finset ι) (p : ℕ), 1 ≤ p →
    betaS U S (2 * p) ≤
      (S.card : ℝ) * ((2 * p - 1)‼ : ℝ) * ((S.card : ℝ) / Fintype.card ι) ^ p

def Tropp : Prop :=
  ∀ (U : Matrix ι ι ℝ), Flat U → ∀ (S : Finset ι), S.Nonempty → ∀ (K : ℕ), 1 ≤ K → ∀ θ : ℝ, 0 < θ →
    betaS U S K ≤ 2 * (S.card : ℝ) * ((K : ℝ) / (Real.exp 1 * θ)) ^ K *
      Real.cosh (θ * S.card / Fintype.card ι) ^ ((Fintype.card ι : ℝ) / S.card)

end Mldsa.LawG.Khin
