import Sylvanite.Spec.Code.Final.ApiWith
import Sylvanite.Spec.Code.Final.Claims
/-!
The API under the options of `apiWith` (`apiOf`), and the claim `AllOptions` that under every option it refines and
plays as the specification does.
-/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl.Code
open Final Bridge Hash Nizk Consts Suites

section
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (D : Data C N) (id : U8)

noncomputable def apiOf (o : Options) {O : Bytes → Block} (h : Hashing O) :
    Scheme Bytes (RB Bytes Block) (Option Bool) := (@apiWith O h id o).scheme D.spec

/-- Under every option the API refines the specification for any hash function, plays every game
as it does, and under a random function has the winning probabilities of `apiPlay`, which
the claims bound (`Row.game` in Spec/Claims/Rom.lean). -/
def AllOptions : Prop := ∀ o,
  (∀ O (h : Hashing O), Nonempty ((apiOf D id o h).Refines (D.spec.mapLeak noAttempt) O) ∧
    (apiOf D id o h).play D.good (fixed O) = (D.spec.mapLeak noAttempt).play D.good (fixed O)) ∧
  ∀ twice (h : ∀ O, Hashing O), playMean (fun O => apiOf D id o (h O)) D.good = apiPlay D id twice h

end

end Sylvanite.Impl.Code
