import Sylvanite.Spec.Lemmas.Math.Oracle.Eager
/-! The law of a program's output from a table of the lazy oracle, and the overlay of a table on a function. -/
open PMF ENNReal
namespace Sylvanite
open Sylvanite.Comp Privacy
variable {Q : Type} {R : Q → Type} [DecidableEq Q] {α : Type} (D : ∀ q, PMF (R q))
/-- The law of the output from table `L`. -/
noncomputable def out (c : Comp Q R α) (L : Log Q R) : PMF α := (c.run (ro D) L).map Prod.fst

/-! ### The overlay of a table on a function -/

/-- The table's answers, and `H` elsewhere. -/
def Log.overlay (L : Log Q R) (H : ∀ q, R q) (q : Q) : R q := (L.get q).getD (H q)

end Sylvanite
