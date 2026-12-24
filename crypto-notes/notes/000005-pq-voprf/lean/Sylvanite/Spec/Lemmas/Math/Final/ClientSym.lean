import Sylvanite.Spec.Lemmas.Math.Final.ClientDefs
/-! What the symmetry arguments need of the client simulator under a fixed function. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model Privacy
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {S : Scheme Q R Leak} (X : S.ClientSim)
/-- What the symmetry arguments need of the simulator under `H`. -/
structure SimLaws (H : ∀ q, R q) : Prop where
  det : ∀ ck d t x, ∃ y, Gives H (X.fn ck d t x) y
  devs : ∀ ck t lens l req st, May H (X.start ck t lens) (l, some (req, st)) → ∀ resp l' d st',
    May H (X.finish st resp) ((l', some d), st') → d.length = lens.length
  once : ∀ st resp o st', May H (X.finish st resp) (o, st') → ∀ resp' o' st'',
    May H (X.finish st' resp') (o', st'') → o'.2 = none

end Sylvanite.Final.Scheme
