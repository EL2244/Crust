import Model.Lighter.Inst
import Model.Smooth.Laws
/-! The rounding noise against discrete Gaussians. -/
namespace Lighter.Row
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
open Skel
/-- The law of the noise is at most F times a product of discrete Gaussians that are wide enough, and it is bounded. -/
structure Wide (R : Row) (F : Rat) : Prop where
  le : ∀ f, 1 ≤ f → f ≤ 63 → ∀ e, pm (R.eLaw f) e ≤ ofRat F * prodTo R.d fun n => DG (ofRat (R.tEq f n)) 0 (e n)
  supp : ∀ f, 1 ≤ f → f ≤ 63 → ∀ e, (R.eLaw f).Supp e → Supp R.d e ∧ ∀ n, (e n).natAbs ≤ 2 ^ 62
  width : ∀ f n, 1 ≤ f → f ≤ 63 → (R.part n).al * R.L * 𝐩ₙ ^ 2 ≤ R.tEq f n * (R.part n).G ∧ R.tEq f n ≤ 2 ^ 110
end Lighter.Row
