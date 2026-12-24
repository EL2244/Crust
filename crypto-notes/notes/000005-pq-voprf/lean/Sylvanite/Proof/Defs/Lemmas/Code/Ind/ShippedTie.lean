import Sylvanite.Spec.Ind.Shipped
import Sylvanite.Proof.Defs.Lemmas.Math.Ind.HolderTie
import Sylvanite.Spec.Math.Final.TransferFamily
import Sylvanite.Spec.Lemmas.Math.Final.ClientLim
import Sylvanite.Spec.Sponge.Lift
import Sylvanite.Spec.Final.Spent
import Sylvanite.Spec.Leak.ExtraClaims
import Sylvanite.Spec.Lemmas.Math.Final.Basic
/-! Every query of `Wire` has an answer. -/
open Aeneas Aeneas.Std ENNReal sylvanite_bridge
namespace Sylvanite.Ind.Shipped
open Final hiding Bytes
open Final.Model Final.Scheme Final.Cl Privacy Function Impl Impl.Tok Tok Tok.Engine Holder holder
open Sylvanite.Comp hiding pure
instance (q : Wire) : Nonempty q.Ans := by
  cases q
  exacts [⟨unmade⟩, ⟨()⟩, ⟨true⟩, ⟨⟨0, 0, fun _ => none, fun _ => .fresh, fun _ => none⟩⟩]

end Sylvanite.Ind.Shipped
