import Sylvanite.Spec.Code.Hashing
import Sylvanite.Spec.Ext
import Sylvanite.Spec.Code.RingDefs
import Sylvanite.Spec.Nizk.Key
import Sylvanite.Spec.Lemmas.Math.Pack
import Sylvanite.Spec.Lemmas.Math.Nizk.Inst
import Sylvanite.Spec.Lemmas.Code.Sponge
import Sylvanite.Spec.Math.Nizk.WireOracle
import Sylvanite.Gen.T.Halves
/-! A default value of `halves.Halves`. -/
open Aeneas Aeneas.Std Result ControlFlow sylvanite_core Finset Polynomial
namespace Sylvanite.Impl.B
open Nizk
instance : Inhabited halves.Halves := ⟨⟨default, default⟩⟩

end Sylvanite.Impl.B
