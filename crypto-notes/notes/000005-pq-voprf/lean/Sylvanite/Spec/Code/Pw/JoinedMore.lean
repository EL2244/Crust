import Sylvanite.Spec.Code.Pw.Joined
import Sylvanite.Spec.Lemmas.Math.Passwords.HardenOblDefs
import Sylvanite.Spec.Math.Passwords.Rom
import Sylvanite.Spec.Lemmas.Math.Quantum.ClosureMore
import Sylvanite.Spec.Uc.Quantum
import Sylvanite.Spec.Lemmas.Math.Quantum.SearchMore
import Sylvanite.Spec.Passwords.Hardening
/-! Games on the code that are never won. -/
open ENNReal
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final Final.Model Code
variable (X : Setting) {M : Model Bytes H} (N : M.Slices)
  (o : Oprf M (Option Bool)) (work : Budget → ℕ) (μ δ : ℕ → ℕ → ℝ≥0∞) (counted : Bool)

/-- Under every hash function the game on the code ends without a crash and says no. -/
def Never {G α RG} (cg : (Bytes → Block) → CodeGame (Bytes × List (Option Bool)) G RG α) (A : Adv M (Option Bool) G RG α) :
    Prop := ∀ O r, r ≠ some false → (cg O).play (M := N.slice O) A r = 0

end Sylvanite.Impl.Pw
