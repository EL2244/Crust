import Sylvanite.Proof.Math.Final.TransferLeak
import Sylvanite.Spec.Final.Unlink
/-! UNLINK under a change of leakage. -/
namespace Sylvanite.Final
open Model Scheme
variable {Q : Type} {R : Q → Type} {M : Model Q R} {Leak Leak' : Type} (f : Leak → Leak')

def Unlink.relabel : ∀ q : Unlink, q.Ans Leak → q.Ans Leak'
  | .load _, r => (r.1.map f, r.2)
  | .start .., r => (r.1.map f, r.2)
  | .finish .., r => (r.1.map f, r.2)
  | .show _, r => r
  | .challenge .., r => r

theorem seeing_unlink (D n m q s) : seeing (M := M) (Cli.relabel f) (unlink D n m q s) =
    Prod.map (Unlink.relabel f q) id <$> unlink D n m q s := by
  cases q
  · rfl
  · rfl
  · rfl
  · simp only [unlink]; split_ifs <;> rfl
  · simp only [unlink]; split_ifs <;> rfl

end Sylvanite.Final
