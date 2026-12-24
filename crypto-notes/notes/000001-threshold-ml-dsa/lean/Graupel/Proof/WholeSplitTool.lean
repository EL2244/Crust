import Common.Tools.Prog
noncomputable section
namespace Graupel.Proof.Whole
open Classical Function Common
variable {Q Z : Type} {R : Q → Type} {V : Z → Type}

def memo (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) : Prog Q R (V z × Tab V) := match T z with
  | some v => pure (v, T)
  | none => (fun v => (v, update T z (some v))) <$> sample (ν z)
def setAt {U : Z → Type} (T : (z : Z) → U z) (z : Z) (v : U z) : (y : Z) → U y := update T z v
theorem update_eq {U : Z → Type} {_ : DecidableEq Z} (T : (z : Z) → U z) (z v) : update T z v = setAt T z v := by
  unfold setAt; congr; exact Subsingleton.elim ..
@[simp] theorem setAt_same {U : Z → Type} (T : (z : Z) → U z) (z v) : setAt T z v z = v := update_self ..
theorem setAt_ne {U : Z → Type} (T : (z : Z) → U z) {z y} (h : y ≠ z) (v) : setAt T z v y = T y := update_of_ne h ..
end Graupel.Proof.Whole
