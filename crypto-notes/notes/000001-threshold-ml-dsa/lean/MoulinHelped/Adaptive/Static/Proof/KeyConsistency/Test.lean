-- Counterpart under static corruption: `MoulinHelped.Proof.KeyConsistency.Test`.
import Moulin.Proof.Chain.OneKey
import MoulinHelped.Adaptive.Static.Proof.KeyConsistency.Plan
open Common Moulin Moulin.Proof Moulin.Proof.OneKey MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof
open Moulin.Engine (nth)

theorem ringMul_cast {n : ℕ} (a : Fin 256 → ℤ) (v : Vec n ℤ) (j : Fin n) (k : Fin 256) :
    ((ringMul a v j k : ℤ) : Fp) = ringMul (fun e => (a e : Fp)) (fun i => (v i : Fp)) j k := by
  simp [ringMul, apply_ite (Int.cast : ℤ → Fp)]
theorem tzOf_eq (c : Proof.Class) (A : Mat) (s : Pair) (qm : Proof.Quotient) (k : Fin (6 * 256)) :
    (tzOf c A s qm k).1 = opened A s qm k := by
  have h1 : ∀ i : Fin (5 * 256), (cut (2944, 0) (keyAndGram c.row s) i).1 = (s.1 i : Fp) := fun i => by
    have := i.2
    simp [cut, keyAndGram, flat, nth, show (i : ℕ) < 2944 by omega, show (i : ℕ) < 2816 by omega, show (i : ℕ) < 1280 by omega]
  have h2 : ∀ i : Fin (6 * 256), (cut (2944, 0) (keyAndGram c.row s) (1280 + i)).1 = (s.2 i : Fp) := fun i => by
    have := i.2
    simp [cut, keyAndGram, flat, nth, show 1280 + (i : ℕ) < 2944 by omega, show 1280 + (i : ℕ) < 2816 by omega,
      show ¬ (1280 + (i : ℕ) < 1280) by omega]
  simp only [tzOf, publicVectorShares, ofP, both, h1, h2, opened]
  push_cast [ringMul_cast]
  simp [nth]
theorem keyTested : KeyTest := fun c A s qm hs => by
  have hr := key_range s hs
  refine ⟨hr, fun h => ?_, passes_of_bits c hr⟩
  obtain ⟨φ, main, -⟩ := opened_live A hr
  have e : (fun k : Fin (6 * 256) => (tzOf c A s qm k).1) = opened A s qm := funext (tzOf_eq c A s qm)
  have h' : ∀ k, (opened A s qm k).val < 2 ^ 20 * q := fun k => by rw [← tzOf_eq]; exact h k k.2
  rw [e]
  exact ((main qm h').1).symm
end MoulinHelped.Adaptive
