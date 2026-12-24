import Model.Lighter.TeDef
import Model.Lighter.TeThCert
import Model.Lighter.RowsOk
import Model.Lighter.TeHD
import Model.Lighter.TeHK65
import Model.Lighter.TeHK65p
import Model.Lighter.TeHK87
import Model.Lighter.TeHK44
/-! The suprema Θ and Θ₀, and the mean of the offset. -/
namespace Lighter
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' avg avgVec)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
theorem Row.off_mean {R : Row} (_ : R.Ok) : avg 𝐩ₙ (fun v => ((R.off v : Nat) : ℝ)) ≤ 67500000 := TeH.off_mean R
theorem Row.off_lt (R : Row) (v : Nat) : R.off v < 𝐠 := by unfold Row.off; omega
theorem theta65 : row65.Theta (thOf th65) 210 ∧ row65.Theta0 (thOf tz65) 104 :=
  ⟨TeH.theta_of ok65 TeH.a65 (by decide), TeH.theta0_of ok65 TeH.z65 (by decide)⟩
theorem theta65p : row65p.Theta (thOf th65p) 210 ∧ row65p.Theta0 (thOf tz65p) 104 :=
  ⟨TeH.theta_of ok65p TeH.a65p (by decide), TeH.theta0_of ok65p TeH.z65p (by decide)⟩
theorem theta87 : row87.Theta (thOf th87) 285 ∧ row87.Theta0 (thOf tz87) 160 :=
  ⟨TeH.theta_of ok87 TeH.a87 (by decide), TeH.theta0_of ok87 TeH.z87 (by decide)⟩
theorem theta44 : row44.Theta (thOf th44) 294 ∧ row44.Theta0 (thOf tz44) 178 :=
  ⟨TeH.theta_of ok44 TeH.a44 (by decide), TeH.theta0_of ok44 TeH.z44 (by decide)⟩
end Lighter
