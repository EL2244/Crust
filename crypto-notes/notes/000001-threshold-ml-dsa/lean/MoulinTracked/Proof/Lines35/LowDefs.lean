import MoulinTracked.Proof.Lines35.LibPaley
import MoulinTracked.Proof.Lines35.SpecNorm
import Moulin.Proof.Renyi.AdPrimA
open MoulinTracked.Proof.Signs35.Names

open Finset
open scoped Nat

namespace MoulinTracked.Proof.Lines35

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

noncomputable def omE (o : ℝ) (l : Fin H) (k : Fin 93) : ℝ := if k.val < 4 then o else weight (lineType l) k / √6422

noncomputable def om (o : ℝ) (S : Names.Sub (Fin H) 93) : ℝ := ∏ e ∈ inc S, omE o e.1 e.2

noncomputable def nt (S : Names.Sub (Fin H) 93) : ℝ := ∏ l, (((S l).card - 1)‼ : ℕ)

noncomputable def lowG (S : Names.Sub (Fin H) 93) (y : Fin H → ℝ) : ℝ := ∑ K ∈ evens 4 52, rho ^ K * GS lines V 1 S K y

lemma low_eq (L : ℕ) (A : Signs) (y : Fin H → ℝ) : low L A y = ∑ S ∈ evenSub L, chiS A S * lowG S y := by
  simp only [low, Z, lowG, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun S _ => sum_congr rfl fun K _ => by ring

def SignBound (o : ℝ) (L p : ℕ) (M : ℝ) : Prop :=
  ∀ (G : Names.Sub (Fin H) 93 → (Fin H → ℝ) → ℝ) (Y : ℝ), 0 ≤ Y → (∀ S, Ad.Tame (G S)) →
    (∀ S ∈ evenSub L, nrm (γ (Fin H)) p (G S) ≤ Y * om o S * nt S) →
    moment p (fun A y => ∑ S ∈ evenSub L, chiS A S * G S y) ≤ (Y * M) ^ p

def MixBound (o : ℝ) (L p : ℕ) (Y : ℝ) : Prop := ∀ S ∈ evenSub L, nrm (γ (Fin H)) p (lowG S) ≤ Y * om o S * nt S

lemma tame_lowG (S : Names.Sub (Fin H) 93) : Ad.Tame (lowG S) :=
  Ad.Tame.sum _ fun _ _ => Ad.Tame.const_mul _ ((Ad.PrimP.tame_chaos _ _ _).rot V).Pi

theorem low_le {o M Y : ℝ} {L p : ℕ} (hY : 0 ≤ Y) (h1 : SignBound o L p M) (h2 : MixBound o L p Y) :
    moment p (low L) ≤ (Y * M) ^ p := by
  rw [show low L = fun A y => ∑ S ∈ evenSub L, chiS A S * lowG S y from funext fun A => funext fun y => low_eq L A y]
  exact h1 lowG Y hY tame_lowG h2

end MoulinTracked.Proof.Lines35
