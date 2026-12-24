-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.AlgRoots`.
import MoulinHelped.Model.MacField
import MoulinHelped.Adaptive.Static.Model.Online
import MoulinHelped.Proof.Check.Fit
open MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open Shared.Gauss (Chal conj)

section One
variable {K : Type} [_root_.Field K] [Fintype K]
theorem card_coin_roots (n : ℕ) (ε : K) (y : ℕ → K) (h : ε ≠ 0 ∨ ∃ b < n, y b ≠ 0) :
    #{r : K | ε + ∑ b ∈ range n, r ^ (b + 1) * y b = 0} ≤ n := by
  have := card_fit_roots (k := K) ε n y h.symm
  simpa only [smul_eq_mul, mul_comm] using this
end One

variable (ε : Kp × Kq)
theorem weighedBy_left (r : Kp × Kq) (y : ℕ → Kp × Kq) : (combineBy r y).1 = ∑ b ∈ range 369, r.1 ^ (b + 1) * (y b).1 := by
  unfold combineBy; dsimp only
theorem weighedBy_right (r : Kp × Kq) (y : ℕ → Kp × Kq) : (combineBy r y).2 = ∑ b ∈ range 81, r.2 ^ (b + 1) * (y b).2 := by
  unfold combineBy; dsimp only
theorem coin_roots_fst (y : ℕ → Kp × Kq) (r₂ : Kq) (h : ε.1 ≠ 0 ∨ ∃ b < 369, (y b).1 ≠ 0) :
    #{r : Kp | (ε + combineBy (r, r₂) y).1 = 0} ≤ 369 := by
  simp only [Prod.fst_add, weighedBy_left]
  exact card_coin_roots 369 ε.1 (fun b => (y b).1) h
theorem coin_roots_snd (y : ℕ → Kp × Kq) (r₁ : Kp) (h : ε.2 ≠ 0 ∨ ∃ b < 81, (y b).2 ≠ 0) :
    #{r : Kq | (ε + combineBy (r₁, r) y).2 = 0} ≤ 81 := by
  simp only [Prod.snd_add, weighedBy_right]
  exact card_coin_roots 81 ε.2 (fun b => (y b).2) h
end MoulinHelped.Adaptive
