import Sylvanite.Spec.Lemmas.Code.ApiLenCode
import Sylvanite.Spec.Code.ProtoTop
import Sylvanite.Spec.Code.ProtoKeys
import Sylvanite.Spec.Code.ProtoNew
import Sylvanite.Spec.Code.NizkClientParams
import Sylvanite.Spec.Lemmas.Code.RsLanes
import Sylvanite.Spec.Lemmas.Code.NizkBVer
import Sylvanite.Spec.Code.NizkPkParams
import Sylvanite.Spec.Math.Numbers.Sizes
/-! The condition `Covers`: the API's length bounds contain the exact maxima of SPEC 2.2 and agree with its fixed sizes. -/
open Aeneas Aeneas.Std sylvanite_core
namespace Sylvanite.Impl.Api
open Suites Consts

/-- The API's bounds contain the exact maxima of SPEC 2.2 and agree with its fixed sizes. -/
def Covers (n : Sizes) (z : SizeRow) : Prop :=
  z.pkMax ≤ n.maxPk ∧ z.requestMax ≤ n.maxReq ∧ n.short = 2 + z.body + num(digestBytes) ∧ n.resp = z.response

instance (n z) : Decidable (Covers n z) := inferInstanceAs (Decidable (_ ∧ _))

end Sylvanite.Impl.Api
