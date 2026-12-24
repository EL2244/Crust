import Model.Lighter.TeHChk
import Model.Lighter.TeDef
import Model.Lighter.TeThCert
import Model.Lighter.Nums
import Model.Lighter.PaOk
import Model.Lighter.TeHD
/-! The mean and the range of the offset. The suprema Θ and Θ₀ are in Test44p. -/
namespace Lighter
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' avg avgVec)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
theorem Row.off_mean {R : Row} (_ : R.Ok) : avg 𝐩ₙ (fun v => ((R.off v : Nat) : ℝ)) ≤ 67500000 := TeH.off_mean R
theorem Row.off_lt (R : Row) (v : Nat) : R.off v < 𝐠 := by unfold Row.off; omega
end Lighter
