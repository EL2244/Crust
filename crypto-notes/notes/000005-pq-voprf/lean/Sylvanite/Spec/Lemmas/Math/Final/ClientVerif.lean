import Sylvanite.Spec.Lemmas.Math.Final.ClientSym
/-! The width of a simulated session: at most `nOut` inputs. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model Privacy
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak)
variable {S}

/-! ### The simulated world -/

/-- A simulated session has at most `nOut` inputs. -/
def ClientSim.Width (X : S.ClientSim) (H : ∀ q, R q) : Prop :=
  ∀ ck t lens l o, May H (X.start ck t lens) (l, some o) → lens.length ≤ S.nOut

end Sylvanite.Final.Scheme
