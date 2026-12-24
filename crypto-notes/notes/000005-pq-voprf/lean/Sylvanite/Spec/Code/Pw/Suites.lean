import Sylvanite.Spec.Code.Pw.PlayApi
import Sylvanite.Spec.Math.Final.SecureSuites
/-!
What the caller supplies for the code games: the hash code, whether the prover runs twice, Argon2id and the shapes of
keys.
-/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final Suites Code sylvanite_core

/-- What the caller supplies: the code of the hash function, whether the prover runs twice, Argon2id, and the shapes of keys. -/
structure Given where
  hs : ∀ O, Hashing O
  twice : Bool
  hard : Stretch → Final.Bytes → Final.Bytes → Final.Bytes
  short : ∀ k s y, (hard k s y).length < 2 ^ 20
  shape : Final.Bytes → Option host.Shape
  resp : ∀ k, ∀ x ∈ shape k, x.response.val < 2 ^ 20

end Sylvanite.Impl.Pw
