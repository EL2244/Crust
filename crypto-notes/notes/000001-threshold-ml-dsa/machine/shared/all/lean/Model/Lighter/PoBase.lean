import Model.Lighter.PoChk
/-! Bounds on the Hermite coefficients, as the later steps read them. -/
namespace Lighter.Po
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
open Rej.Num Rej.Num.NumSAux Rej.PiecesAux
structure Coef (c : Nat → ℝ) (e : List Nat) (tl : Nat) : Prop where
  odd : ∀ d, d % 2 = 1 → c d = 0
  le : ∀ j, j < e.length → e2 c (2 * j) * 2 ^ 200 ≤ at' e j
  tail : ∀ T, sumTo T (fun i => e2 c (2 * (e.length + i))) * 2 ^ 200 ≤ (tl : ℝ)
/-- The main polynomial. -/
noncomputable def main (n : Nat) (U : Nat → Nat → ℝ) (c : Nat → ℝ) (R : Nat) (y : Nat → ℝ) : ℝ := sumTo R fun r => piece n U c 1 (2 * r) y
end Lighter.Po
