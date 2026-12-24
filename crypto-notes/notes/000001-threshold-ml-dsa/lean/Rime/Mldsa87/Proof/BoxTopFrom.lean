import Rime.Mldsa87.Proof.BoxBuilt
import Rime.Mldsa87.Proof.BoxEarly
import Rime.Mldsa87.Proof.BoxFront
import Rime.Mldsa87.Proof.BoxJoinTop
import Rime.Mldsa87.Proof.BoxLateAll
import Rime.Mldsa87.Proof.BoxLawPeel
import Rime.Mldsa87.Proof.BoxSamp
import Rime.Mldsa87.Proof.BoxTopJoin
import Rime.Mldsa87.Proof.BoxTopTokens
namespace Rime.Mldsa87.Box
theorem bound_from (ends : Ideal.Ends) : Bound :=
  bound_of given (shape given) (early given) guards (samples given) (fronts given) Tokens.jump lates (images given) (rejects given)
    (peels given) (joins given) ends
end Rime.Mldsa87.Box
