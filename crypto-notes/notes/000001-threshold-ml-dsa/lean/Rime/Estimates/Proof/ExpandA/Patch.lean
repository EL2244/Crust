import Quantum.Proof.BaseServe
import Rime.Estimates.Proof.ExpandA.Game
noncomputable section
namespace Rime.Estimates.Wide.Patched
open Classical Function Common
section
variable {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
def Over (T T' : Tab V) : Prop := ∀ z v, T z = some v → T' z = some v
def pin (T : Tab V) (z : Z) : Prog Z V (V z) := (T z).elim (.ask z .ret) .ret
def After (t : Prog Z V α) (Q : α → Tab V → Prop) : Prop := ∀ (β : Type) (k k' : α → Prog Z V β) T,
  (∀ a T', Over T T' → Q a T' → lazy ν (k a) T' = lazy ν (k' a) T') → lazy ν (t >>= k) T = lazy ν (t >>= k') T
end
section
variable {Y Z : Type} {V : Z → Type}
def patch' (rho : Key) (A : Mat) : Prog (Spot ⊕ Z) (Side V) Patch :=
  each 6 fun r => each 5 fun s => .ask (.inl (rho, r, s)) fun u => .ret (fill (ntt (A r s)) u.1)
def Made (rho : Key) (M : Mat) (P : Patch) (U : Tab (Side V)) : Prop :=
  ∀ a b, ∃ u : Full, U (.inl (rho, a, b)) = some u ∧ P a b = fill (ntt (M a b)) u.1
end
end Rime.Estimates.Wide.Patched
