import Sylvanite.Spec.Code.Final.Suites
import Sylvanite.Spec.Final.Data
import Sylvanite.Spec.Lemmas.Math.Final.TransferLeak
import Sylvanite.Spec.Math.Final.TransferFamily
import Sylvanite.Spec.Final.Correct
import Sylvanite.Spec.Math.Final.Setting
import Sylvanite.Spec.Lemmas.Math.Final.LengthsMore
import Sylvanite.Spec.Math.Final.TransferVia
/-! The functions of code/core/src/api.rs as a scheme (`api`), its games (`apiPlay`), and the claim that it plays them as
the specification does (`Plays`). -/
open Aeneas Aeneas.Std
namespace Sylvanite.Impl.Code
open Final Bridge Hash
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (D : Data C N) (id : U8)

/-- The API of suite `id`, with hash primitives `h` that compute `O`. It shows whether a call
returned and whether Blind refused its input. -/
noncomputable def api (twice : Bool) {O : Bytes → Block} (h : Hashing O) :
    Scheme Bytes (RB Bytes Block) (Option Bool) := (@apiCalls O h id twice).scheme D.spec

/-- The games of the API when its hash function is uniformly random. -/
noncomputable def apiPlay (twice : Bool) (h : ∀ O, Hashing O) : Play Rom (Option Bool) :=
  playMean (fun O => api D id twice (h O)) D.good

/-- A generated key defines the function that the server evaluates, and the test of an output
compares it with that function. -/
def Sound {Q R Leak} (S : Scheme Q R Leak) (H : ∀ q, R q) : Prop :=
  ∀ s ∈ S.seed.support, ∀ l sk pk, (l, some (sk, pk)) ∈ ((S.keyGen s).eval H).support → ∀ t x,
    (S.fn pk (S.ref sk) t x).eval H = ((S.evaluate sk t x).eval H).map Prod.snd ∧
    ∀ y, ((S.verify sk t x y).eval H).map Prod.snd =
      ((S.evaluate sk t x).eval H).map fun o => decide (o.2 = some y)

/-- For any hash function, the code's SHAKE256 (`Hashing.shake`) among them, the API plays every
game as the specification does, the honest runs of Spec/Final/Correct.lean included. -/
def Plays : Prop := ∀ twice O (h : Hashing O),
  (api D id twice h).play D.good (fixed O) = (D.spec.mapLeak noAttempt).play D.good (fixed O) ∧
    Sound (api D id twice h) O ∧
    (∀ ok A, ((api D id twice h).honest ok A).eval O = (D.spec.honest ok A).eval O) ∧
    ∀ ok A, ((api D id twice h).blinds ok A).eval O = (D.spec.blinds ok A).eval O

end Sylvanite.Impl.Code
