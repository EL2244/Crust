import Sylvanite.Spec.Tokens.Base64
import Sylvanite.Spec.Lemmas.Math.Hash
import Sylvanite.Spec.Code.HashView
import Sylvanite.Spec.Lemmas.Eqns.Impl.HashView
/-! `bytesV` on the empty list and on a cons. -/
open Aeneas Aeneas.Std
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok

@[simp] theorem bytesV_cons (a : U8) (b : List U8) : bytesV (a :: b) = a.bv :: bytesV b := rfl
@[simp] theorem bytesV_nil : bytesV [] = [] := rfl
end Sylvanite.Impl.Tok
