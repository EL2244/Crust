import Rime.Mldsa87.Proof.BoxTopGiven
import Rime.Mldsa87.Proof.EndFlip
import Rime.Mldsa87.Proof.EndPlant
import Rime.Mldsa87.Proof.EndSis
import Rime.Mldsa87.Proof.EndStopTop
import Rime.Mldsa87.Proof.EndTopJoin
namespace Rime.Mldsa87.Ideal
theorem ends : Ends := ends_of given (stops given) (plants given) (guards given) (keys given) (flips given) (solves given)
end Rime.Mldsa87.Ideal
