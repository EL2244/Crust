import Rime.Proof.Lemmas.CommitReveal.GESib

open Finset

namespace Rime.Lemmas.Energy
open Rime.Lemmas.SampleInBall (ball mem_ball)

def eps (m k : Fin 256) : ℤ := if m.val + k.val < 256 then 1 else -1
def acZ (c : Fin 256 → ℤ) (m : Fin 256) : ℤ := ∑ k, eps m k * c (m + k) * c k
def EnZ (c : Fin 256 → ℤ) : ℤ := ∑ m ∈ univ.erase 0, acZ c m ^ 2
def Adm (FILT : ℤ) (c : Fin 256 → ℤ) : Prop := ∑ m ∈ (univ : Finset (Fin 256)).filter (fun m => 1 ≤ m.val ∧ m.val ≤ 127), acZ c m ^ 2 ≤ FILT

instance (FILT : ℤ) : DecidablePred (Adm FILT) := fun c => by unfold Adm; infer_instance

structure SetC where
  WC : ℕ
  E0 : ℤ
  CAP : ℤ
  FILT : ℤ
def s65 : SetC := ⟨49, 112896, 4, 2048⟩
def s87 : SetC := ⟨60, 208860, 5, 3042⟩

def AcBound : Prop := ∀ τ : ℕ, 1 ≤ τ → ∀ c ∈ ball τ, ∀ m : Fin 256, m ≠ 0 → |acZ c m| ≤ (τ : ℤ) - 1
def EnBound : Prop := ∀ τ : ℕ, ∀ c ∈ ball τ, EnZ c ≤ ((τ : ℤ) - 1) ^ 2 * τ
def AdmIff : Prop := ∀ (FILT : ℤ) (c : Fin 256 → ℤ), Adm FILT c ↔ EnZ c ≤ 2 * FILT
def EnMean : Prop := ∀ τ : ℕ, τ ≤ 256 →
  255 * ∑ c ∈ ball τ, EnZ c = ((ball τ).card : ℤ) * (τ * (τ - 1) * 254 : ℕ)
def AdmProb (S : SetC) (pa : ℝ) : Prop :=
  (((ball S.WC).filter fun c => ¬ Adm S.FILT c).card : ℝ) ≤ (1 - pa) * (ball S.WC).card

end Rime.Lemmas.Energy
